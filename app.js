/**
 * FLORESTAS DE PORTUGAL — Main Application Logic
 * Integrates DGT COS 2025 WMS with exact CQL polygon filtering,
 * Esri Dark Gray Canvas base map (free, no API key),
 * Active phenomena breakdown (what is blooming, fruiting, yellowing right now),
 * Informative map marker badges, and trilingual UI (ru, pt, en).
 */

(function () {
  'use strict';

  if (typeof window.FLORESTAS_DATA === 'undefined') {
    console.error('FLORESTAS_DATA not found. Make sure data.js is loaded prior to app.js');
    return;
  }

  const DATA = window.FLORESTAS_DATA;

  // =========================================================================
  // Core Utilities
  // =========================================================================
  function t3(ru, pt, en) {
    return state.lang === 'ru' ? ru : state.lang === 'pt' ? pt : en;
  }

  function normSearch(str) {
    return String(str == null ? '' : str)
      .normalize('NFD')
      .replace(/[\u0300-\u036f]/g, '')
      .toLowerCase();
  }

  function safeHttpUrl(url) {
    const s = String(url == null ? '' : url).trim();
    return /^https?:\/\//i.test(s) ? s : '';
  }

  function haversineKm(lat1, lng1, lat2, lng2) {
    const toRad = d => (d * Math.PI) / 180;
    const R = 6371;
    const dLat = toRad(lat2 - lat1);
    const dLng = toRad(lng2 - lng1);
    const a =
      Math.sin(dLat / 2) * Math.sin(dLat / 2) +
      Math.cos(toRad(lat1)) * Math.cos(toRad(lat2)) *
      Math.sin(dLng / 2) * Math.sin(dLng / 2);
    return 2 * R * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a));
  }

  function getTodayDateInfo() {
    const now = new Date();
    const month = now.getMonth() + 1;
    const day = now.getDate();
    const year = now.getFullYear();
    const decade = day <= 10 ? 'early' : day <= 20 ? 'mid' : 'late';
    return { month, day, year, decade };
  }

  const TODAY_MONTH_SHORT = {
    ru: ['янв', 'фев', 'мар', 'апр', 'мая', 'июн', 'июл', 'авг', 'сен', 'окт', 'ноя', 'дек'],
    pt: ['Jan', 'Fev', 'Mar', 'Abr', 'Mai', 'Jun', 'Jul', 'Ago', 'Set', 'Out', 'Nov', 'Dez'],
    en: ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec']
  };

  function formatTodayButton(lang) {
    const td = getTodayDateInfo();
    const mon = (TODAY_MONTH_SHORT[lang] || TODAY_MONTH_SHORT.pt)[td.month - 1];
    if (lang === 'ru') return `Сегодня (${td.day} ${mon})`;
    if (lang === 'pt') return `Hoje (${td.day} ${mon})`;
    return `Today (${td.day} ${mon})`;
  }

  function formatSeasonTag(month, lang) {
    const year = getTodayDateInfo().year;
    if (month === 12 || month === 1 || month === 2) {
      return `${lang === 'ru' ? 'Зима' : lang === 'pt' ? 'Inverno' : 'Winter'} ${year}`;
    }
    if (month >= 3 && month <= 5) {
      return `${lang === 'ru' ? 'Весна' : lang === 'pt' ? 'Primavera' : 'Spring'} ${year}`;
    }
    if (month >= 6 && month <= 8) {
      return `${lang === 'ru' ? 'Лето' : lang === 'pt' ? 'Verão' : 'Summer'} ${year}`;
    }
    return `${lang === 'ru' ? 'Осень' : lang === 'pt' ? 'Outono' : 'Autumn'} ${year}`;
  }

  const initialToday = getTodayDateInfo();

  // =========================================================================
  // Application State
  // =========================================================================
  const state = {
    lang: 'ru', // Default to Russian as requested
    month: initialToday.month,
    decade: initialToday.decade, // 'early' (1-10), 'mid' (11-20), 'late' (21-31)
    // Combinable filters: OR inside a group, AND between groups; empty set = no restriction
    forestTypes: new Set(), // 'eucalyptus', 'pine', 'deciduous', 'montado', 'orchard_shrub'
    specificSpecies: 'all', // 'all' or speciesId (e.g. 'castanea_sativa')
    phenoStates: new Set(), // 'flowering', 'fruiting', 'foliage_yellowing', 'foliage_fallen', 'foliage_green'
    searchQuery: '',
    activeTab: 'filters', // 'filters', 'locations', 'species', 'stats'
    sidebarCollapsed: false,
    wmsEnabled: true,
    cpvEnabled: false,
    wmsOpacity: 0.85, // High clarity default
    inatLiveEnabled: true,
    markersVisible: true,
    baseMapIndex: 0, // 0: Esri Dark Gray, 1: Esri Topo, 2: Esri Satellite
    selectedLocation: null,
    selectedSpecies: null,
    inspectedParcel: null,
    mapMode: 'forests', // 'forests' or 'minerals'
    minerals: {
      activeTab: 'filters', // 'filters' or 'results'
      layers: { minerals: true, cave: true, cave_mce: true, mine: true, mine_abandoned: true },
      areaGroups: null, // null = all LNEG potential-area groups visible; otherwise a Set of group keys
      group: 'all',
      substance: 'all',
      sort: 'name',
      query: ''
    }
  };

  // Official DGT mainland Portugal bounds (COS-S2:cos2025v1-s2 EX_GeographicBoundingBox)
  const PORTUGAL_WMS_BOUNDS = [[36.70, -9.90], [42.20, -6.15]];
  const COS_OVERVIEW_URL = 'cos-overview.png';
  const COS_OVERVIEW_MAX_ZOOM = 8;
  const INAT_CACHE_TTL_MS = 5 * 60 * 1000;

  // Map and layer references
  let map = null;
  let baseTileLayers = [];
  let cosOverviewLayer = null;
  let cosOverviewFailed = false;
  let wmsLayer = null;
  let lastWmsCql = null;
  let lastWmsZoomWasOverview = true;
  let cpvLayer = null;
  let locationsLayerGroup = null;
  let inatLayerGroup = null;
  let highlightParcelLayer = null;

  // Request sequence guards, abort controllers & caches
  let inatMapReqId = 0;
  let inatMapAbort = null;
  let inatModalReqId = 0;
  let inatModalAbort = null;
  let parcelReqId = 0;
  let parcelAbort = null;
  let inatLastCount = null; // null = not loaded, number = loaded count, 'error' = failed
  const inatMapCache = new Map();

  // Dirty flags for lazy-rendered sidebar tabs
  const sidebarTabDirty = { locations: true, species: true, stats: true };

  // Location status memoization cache keyed by `${month}.${decade}`
  let locStatusCacheKey = '';
  const locStatusCache = new Map();

  // Marker cache for quick lookup
  const locationMarkers = {};

  // =========================================================================
  // UI Translations Dictionary
  // =========================================================================
  const UI_STRINGS = {
    ru: {
      appTitle: 'Леса Португалии',
      pageTitle: 'Леса Португалии — Фенологический гид, распространение и осенний трекер',
      appSubtitle: 'Официальная карта DGT COS 2025 • Фенология • Осенний трекер листвы',
      dataSourcesBadge: 'Источники DGT',
      dateSelectorLabel: 'Сезон и дата',
      btnResetToday: 'Сегодня',
      labelMonth: 'Месяц года',
      labelDecade: 'Период / Декада',
      decadeEarly: 'Начало (1–10)',
      decadeMid: 'Середина (11–20)',
      decadeLate: 'Конец (21–31)',
      decadeEarlyShort: '1–10',
      decadeMidShort: '11–20',
      decadeLateShort: '21–31',
      modeAll: 'Все леса',
      modeAutumn: 'Осень',
      modeBlooming: 'Цветы и плоды',
      titleForestType: 'Тип леса',
      forestAll: 'Все',
      forestEucalyptus: 'Эвкалипт',
      forestPine: 'Сосны и хвойные',
      forestDeciduous: 'Листопадные',
      forestMontado: 'Монтадо',
      forestOrchard: 'Сады и рожковое',
      titlePhenoFilter: 'Фенология и листва',
      phenoAll: 'Все',
      phenoFlowering: 'Цветение',
      phenoFruiting: 'Спелые плоды',
      phenoYellowing: 'Золотая листва',
      phenoFallen: 'Опавшая листва',
      phenoGreen: 'Зелёная крона',
      titleSpeciesFilter: 'Конкретный вид',
      titleMapLayers: 'Слои карты',
      labelSpecificSpecies: 'Конкретный вид (изолировать полигоны WMS)',
      allSpeciesOption: 'Все виды',
      titleActivePheno: 'Сейчас в природе',
      sectionFruiting: '🌰 Плодоносят сейчас',
      sectionFlowering: '🌸 Цветут сейчас',
      sectionFoliage: '🍂 Листва и листопад',
      labelToggleCos: 'Полигоны DGT COS 2025',
      descWmsCos: 'Фильтр CQL в реальном времени',
      labelWmsOpacity: 'Прозрачность COS',
      labelToggleCpv: 'Потери DGT CPV (2025–2026)',
      descWmsCpv: 'Спутниковый мониторинг (DRFloresta:CPV)',
      labelToggleInat: 'Наблюдения iNaturalist',
      descInatLive: 'Проверенные фото (2016–2026)',
      searchPlaceholder: 'Поиск лесов, видов, гор, троп...',
      tabFilters: 'Фильтры',
      tabLocations: 'Места',
      tabSpecies: 'Виды',
      tabStats: 'IFN6',
      btnResetShort: 'Сбросить',
      jumpPlaces: 'К местам →',
      toggleSidebarHide: 'Скрыть панель',
      toggleSidebarShow: 'Показать панель',
      basemapDark: 'Тёмная',
      basemapTopo: 'Топо',
      basemapSat: 'Спутник',
      mapHint: 'Кликните на карту для анализа участка DGT COS 2025',
      basemapTitle: 'Сменить базовую карту (Тёмная / Топо / Спутник)',
      btnMarkersOn: 'Метки',
      btnMarkersOff: 'Без меток',
      legendTitle: 'Легенда',
      legendMarkers: 'Лесные массивы и горные хребты',
      legendPheno: 'Состояние листвы и плодов',
      legendCos: 'Официальные цвета WMS DGT COS 2025 v1',
      legEuc: 'Эвкалипты',
      legPine: 'Сосновые',
      legDeciduous: 'Листопадные леса',
      legMontado: 'Монтадо (пробка / каменный дуб)',
      legOrchard: 'Сады и рожковые рощи',
      legFolYellow: 'Золотая / Жёлтая листва',
      legFolFallen: 'Опавшая листва',
      legFlowering: 'Цветение',
      legFruiting: 'Спелые плоды',
      legCosBroadleaf: 'Лиственные',
      legCosConifer: 'Хвойные',
      legCosMontado: 'Агролесоводство',
      legCosOrchard: 'Сады',
      inspectorTitle: 'Сведения об участке земли DGT',
      lblPropName: 'Тип покрова (N4):',
      lblPropCode: 'Код COS 2025:',
      lblPropArea: 'Площадь полигона:',
      lblPropCoords: 'Координаты:',
      lblPropRegion: 'Ближайшее место:',
      btnZoomParcel: 'Приблизить к участку',
      sourcesKicker: 'Прозрачность данных и методология',
      sourcesTitle: 'Официальные источники и фенологическая модель (2016–2026)',
      srcTitleCos: 'Карта землепользования и покрова (COS 2025 v1 & COS 2023)',
      srcTitleCpv: 'Картография потерь растительности (CPV 2025–2026)',
      srcTitleIfn6: '6-я Национальная лесная инвентаризация (IFN6)',
      srcTitleInat: 'Сеть гражданской науки iNaturalist & Flora-On',
      srcTitlePheno: 'Трекер осенней листвы и сезонного цветения',
      srcTitleLneg: 'LNEG CRM2023 / SIORMINP, потенциальные зоны и пещеры MCE',
      srcTitleOsm: 'Пещеры, шахты и штольни (OpenStreetMap)',
      srcEndpoint: 'Адрес',
      srcLayer: 'Слой',
      srcProjection: 'Проекция',
      srcPhenoTag: 'Фенологическая модель',
      srcPhenoYear: 'Биоклиматическая калибровка',
      srcSnapshot: 'Снимок',
      descDgtCpv: 'Оперативный спутниковый мониторинг потерь древесного покрова и гарей за гидрологический год 2025–2026. Опциональный слой включается на боковой панели.',
      descLneg: 'В режиме «Минералы»: проявления критического и стратегического сырья ЕС (CRM2023), зоны минерального потенциала (2022, только геологический потенциал) и карстовые пещеры массива Maciço Calcário Estremenho.',
      descOsm: 'Координаты входов в пещеры, шахты и заброшенные выработки от сообщества OpenStreetMap (ODbL). Данные неполны; шахты без тега заброшенности помечены как «статус не указан».',
      btnUnderstand: 'Понятно / Исследовать карту',
      detailNowHeading: 'Состояние в выбранный период',
      lblBoxFoliage: 'Осенняя листва',
      lblBoxFlowering: 'Цветение',
      lblBoxFruiting: 'Плоды & Семена',
      detailPhenoChart: 'Годовой фенологический календарь (12 месяцев)',
      chartLegend: '🌸 Цветение • 🌰 Плоды • 🍂 Золотая листва • 🍁 Листопад • 🪵 Голые ветви',
      detailTrailsHeading: 'Рекомендуемые пешеходные маршруты',
      detailSpeciesLocationsHeading: 'Ключевые места для этого вида',
      detailInatPhotos: 'Полевые фотонаблюдения (iNaturalist)',
      btnRefreshInat: 'Обновить фото',
      inatLoading: 'Загрузка фотонаблюдений iNaturalist...',
      detailSourcesSummary: 'Источники и примечания',
      btnClose: 'Закрыть',
      btnLocateMap: 'Показать на карте',
      btnFilterSpeciesMap: 'Показать вид на карте',
      loadingLocations: 'Загрузка лесов и пешеходных маршрутов...',
      noResults: 'По вашему запросу ничего не найдено',
      walkScore: 'Оценка для осенних прогулок',
      elevation: 'Высота',
      routePR: 'Пешеходный маршрут',
      statNationalTitle: '6-я Национальная лесная инвентаризация (IFN6)',
      statNationalDesc: 'Леса покрывают 3,2 млн га (35,8% территории материковой Португалии), ещё 2,6 млн га занимают кустарники и пастбища.',
      statLblCover: 'Площадь лесов Португалии',
      statLblEuc: 'Эвкалипт (26.2%)',
      statLblCork: 'Пробковый дуб (22.3%)',
      statLblPine: 'Приморская сосна (22.1%)',
      statSpeciesChartTitle: 'Доля пород по IFN6 (2019)',
      statRegionalTitle: 'Лесистость по регионам NUTS II',
      ariaMapMode: 'Режим карты',
      ariaSidebarTabs: 'Разделы',
      ariaPresets: 'Быстрые пресеты',
      ariaForestType: 'Фильтр по типу леса',
      ariaPheno: 'Фильтр по фенологии',
      ariaLegend: 'Легенда карты',
      ariaInspector: 'Инспектор участка DGT',
      ariaClose: 'Закрыть',
      ariaClearSearch: 'Очистить поиск',
      ariaPrevMonth: 'Предыдущий месяц',
      ariaNextMonth: 'Следующий месяц',
      ariaSheetHandle: 'Фильтры',
      ariaLocatePlace: 'Показать на карте',
      ariaDismissHint: 'Скрыть подсказку'
    },

    pt: {
      appTitle: 'Florestas de Portugal',
      pageTitle: 'Florestas de Portugal — Guia Fenológico, Distribuição & Rastreador de Outono',
      appSubtitle: 'Distribuição Oficial DGT COS 2025 • Fenologia • Folhagem Outonal',
      dataSourcesBadge: 'Fontes DGT',
      dateSelectorLabel: 'Época e data',
      btnResetToday: 'Hoje',
      labelMonth: 'Mês do Ano',
      labelDecade: 'Período / Década',
      decadeEarly: 'Início (dias 1–10)',
      decadeMid: 'Meio (dias 11–20)',
      decadeLate: 'Fim (dias 21–31)',
      decadeEarlyShort: '1–10',
      decadeMidShort: '11–20',
      decadeLateShort: '21–31',
      modeAll: 'Todas',
      modeAutumn: 'Outono',
      modeBlooming: 'Flor e fruto',
      titleForestType: 'Tipo de floresta',
      forestAll: 'Todas',
      forestEucalyptus: 'Eucalipto',
      forestPine: 'Pinhais',
      forestDeciduous: 'Caducifólias',
      forestMontado: 'Montado',
      forestOrchard: 'Pomares e alfarroba',
      titlePhenoFilter: 'Fenologia e folhas',
      phenoAll: 'Todos',
      phenoFlowering: 'Floração',
      phenoFruiting: 'Fruto maduro',
      phenoYellowing: 'Folhas douradas',
      phenoFallen: 'Folhas caídas',
      phenoGreen: 'Copa verde',
      titleSpeciesFilter: 'Espécie específica',
      titleMapLayers: 'Camadas do mapa',
      labelSpecificSpecies: 'Espécie específica (isolar polígonos WMS)',
      allSpeciesOption: 'Todas as espécies',
      titleActivePheno: 'Agora na natureza',
      sectionFruiting: '🌰 Em fruto agora',
      sectionFlowering: '🌸 Em floração agora',
      sectionFoliage: '🍂 Folhagem e queda',
      labelToggleCos: 'Polígonos DGT COS 2025',
      descWmsCos: 'Filtro CQL em tempo real',
      labelWmsOpacity: 'Opacidade COS',
      labelToggleCpv: 'Perdas DGT CPV (2025–2026)',
      descWmsCpv: 'Deteção por satélite (DRFloresta:CPV)',
      labelToggleInat: 'Observações iNaturalist',
      descInatLive: 'Registos validados (2016–2026)',
      searchPlaceholder: 'Pesquisar serras, matas, espécies...',
      tabFilters: 'Filtros',
      tabLocations: 'Locais',
      tabSpecies: 'Espécies',
      tabStats: 'IFN6',
      btnResetShort: 'Limpar',
      jumpPlaces: 'Ver locais →',
      toggleSidebarHide: 'Ocultar painel',
      toggleSidebarShow: 'Mostrar painel',
      basemapDark: 'Escuro',
      basemapTopo: 'Topo',
      basemapSat: 'Satélite',
      mapHint: 'Clique no mapa para consultar a parcela DGT COS 2025',
      basemapTitle: 'Mudar mapa de base (Escuro / Topo / Satélite)',
      btnMarkersOn: 'Marcadores',
      btnMarkersOff: 'Sem marcadores',
      legendTitle: 'Legenda',
      legendMarkers: 'Marcadores Florestais & Serras',
      legendPheno: 'Estado das Folhas & Frutos',
      legendCos: 'Cores Oficiais WMS DGT COS 2025 v1',
      legEuc: 'Eucaliptais',
      legPine: 'Pinhais & Resinosas',
      legDeciduous: 'Folhosas caducifólias',
      legMontado: 'Montado (Sobreiro/Azinheira)',
      legOrchard: 'Pomares & Alfarrobais',
      legFolYellow: 'Folhas Douradas / Amarelas',
      legFolFallen: 'Folhas caídas',
      legFlowering: 'Floração',
      legFruiting: 'Fruto maduro',
      legCosBroadleaf: 'Folhosas',
      legCosConifer: 'Resinosas',
      legCosMontado: 'Agroflorestal',
      legCosOrchard: 'Pomar',
      inspectorTitle: 'Informação da Parcela de Solo',
      lblPropName: 'Uso do Solo (N4):',
      lblPropCode: 'Código COS 2025:',
      lblPropArea: 'Área do Polígono:',
      lblPropCoords: 'Coordenadas:',
      lblPropRegion: 'Local mais próximo:',
      btnZoomParcel: 'Aproximar Parcela',
      sourcesKicker: 'Transparência & Dados Oficiais',
      sourcesTitle: 'Fontes Oficiais & Metodologia Fenológica (2016–2026)',
      srcTitleCos: 'Carta de Ocupação do Solo (COS 2025 v1 & COS 2023)',
      srcTitleCpv: 'Cartografia de Perdas de Vegetação (CPV 2025–2026)',
      srcTitleIfn6: '6.º Inventário Florestal Nacional (IFN6)',
      srcTitleInat: 'Rede de Ciência Cidadã iNaturalist & Flora-On',
      srcTitlePheno: 'Rastreador de Folhagem Outonal & Floração Sazonal',
      srcTitleLneg: 'LNEG CRM2023 / SIORMINP, Áreas Potenciais & Grutas MCE',
      srcTitleOsm: 'Grutas, Minas e Galerias (OpenStreetMap)',
      srcEndpoint: 'Endpoint',
      srcLayer: 'Camada',
      srcProjection: 'Projeção',
      srcPhenoTag: 'Modelo Fenológico',
      srcPhenoYear: 'Calibração Bioclimática',
      srcSnapshot: 'Recolha',
      descDgtCpv: 'Monitorização contínua por satélite das perdas de coberto vegetal e áreas ardidas no ano hidrológico 2025–2026. Camada opcional nos controlos laterais.',
      descLneg: 'No modo Minerais: ocorrências de matérias-primas críticas e estratégicas da UE (CRM2023), zonas potenciais de recursos minerais (2022, apenas potencial geológico) e algares/grutas do Maciço Calcário Estremenho.',
      descOsm: 'Entradas de grutas, minas e minas abandonadas do OpenStreetMap (© colaboradores do OpenStreetMap, licença ODbL). Os dados são incompletos; minas sem etiqueta de abandono têm estado desconhecido.',
      btnUnderstand: 'Entendido / Explorar Mapa',
      detailNowHeading: 'Estado no Período Selecionado',
      lblBoxFoliage: 'Folhagem de Outono',
      lblBoxFlowering: 'Floração',
      lblBoxFruiting: 'Fruto & Semente',
      detailPhenoChart: 'Calendário Fenológico Anual (12 Meses)',
      chartLegend: '🌸 Flor • 🌰 Fruto • 🍂 Folha Dourada • 🍁 Queda • 🪵 Ramo Despido',
      detailTrailsHeading: 'Trilhos Pedonais Recomendados',
      detailSpeciesLocationsHeading: 'Locais Notáveis para Esta Espécie',
      detailInatPhotos: 'Observações & Fotografias de Campo (iNaturalist)',
      btnRefreshInat: 'Atualizar Fotografias',
      inatLoading: 'A carregar registos fotográficos do iNaturalist...',
      detailSourcesSummary: 'Fontes e notas',
      btnClose: 'Fechar',
      btnLocateMap: 'Centrar no Mapa',
      btnFilterSpeciesMap: 'Filtrar espécie no mapa',
      loadingLocations: 'A carregar florestas e percursos de outono...',
      noResults: 'Nenhum local ou espécie encontrada para estes filtros',
      walkScore: 'Classificação para passeios de outono',
      elevation: 'Altitude',
      routePR: 'Percurso Pedestre',
      statNationalTitle: 'Inventário Florestal Nacional (IFN6)',
      statNationalDesc: 'Portugal possui 3,2 milhões de hectares de floresta (35,8% do território continental), complementados por 2,6 milhões de ha de matos e pastagens.',
      statLblCover: 'Área Florestal Nacional',
      statLblEuc: 'Eucalipto (26.2%)',
      statLblCork: 'Sobreiro / Montado (22.3%)',
      statLblPine: 'Pinheiro-bravo (22.1%)',
      statSpeciesChartTitle: 'Composição por Espécie (IFN6 2019)',
      statRegionalTitle: 'Distribuição Regional NUTS II',
      ariaMapMode: 'Modo do mapa',
      ariaSidebarTabs: 'Secções',
      ariaPresets: 'Predefinições rápidas',
      ariaForestType: 'Filtrar por tipo florestal',
      ariaPheno: 'Filtrar por estado fenológico',
      ariaLegend: 'Legenda do mapa',
      ariaInspector: 'Inspetor de parcela DGT',
      ariaClose: 'Fechar',
      ariaClearSearch: 'Limpar pesquisa',
      ariaPrevMonth: 'Mês anterior',
      ariaNextMonth: 'Mês seguinte',
      ariaSheetHandle: 'Filtros',
      ariaLocatePlace: 'Centrar no mapa',
      ariaDismissHint: 'Fechar dica'
    },

    en: {
      appTitle: 'Forests of Portugal',
      pageTitle: 'Forests of Portugal — Phenology Guide, Distribution & Autumn Tracker',
      appSubtitle: 'Official DGT COS 2025 Distribution • Phenology • Autumn Foliage',
      dataSourcesBadge: 'DGT Sources',
      dateSelectorLabel: 'Season & date',
      btnResetToday: 'Today',
      labelMonth: 'Month of the Year',
      labelDecade: 'Period / Ten-day Period',
      decadeEarly: 'Early (days 1–10)',
      decadeMid: 'Mid (days 11–20)',
      decadeLate: 'Late (days 21–31)',
      decadeEarlyShort: '1–10',
      decadeMidShort: '11–20',
      decadeLateShort: '21–31',
      modeAll: 'All',
      modeAutumn: 'Autumn',
      modeBlooming: 'Bloom & fruit',
      titleForestType: 'Forest type',
      forestAll: 'All',
      forestEucalyptus: 'Eucalyptus',
      forestPine: 'Pine & conifers',
      forestDeciduous: 'Deciduous',
      forestMontado: 'Montado',
      forestOrchard: 'Orchards & carob',
      titlePhenoFilter: 'Phenology & foliage',
      phenoAll: 'All',
      phenoFlowering: 'Flowering',
      phenoFruiting: 'Ripe fruit',
      phenoYellowing: 'Golden foliage',
      phenoFallen: 'Fallen leaves',
      phenoGreen: 'Evergreen',
      titleSpeciesFilter: 'Specific species',
      titleMapLayers: 'Map layers',
      labelSpecificSpecies: 'Specific species (isolate WMS polygons)',
      allSpeciesOption: 'All species',
      titleActivePheno: 'Happening now',
      sectionFruiting: '🌰 Fruiting now',
      sectionFlowering: '🌸 Flowering now',
      sectionFoliage: '🍂 Foliage & leaf drop',
      labelToggleCos: 'DGT COS 2025 Polygons',
      descWmsCos: 'Real-time CQL filter',
      labelWmsOpacity: 'COS opacity',
      labelToggleCpv: 'DGT CPV Loss (2025–2026)',
      descWmsCpv: 'Monthly satellite detection (DRFloresta:CPV)',
      labelToggleInat: 'iNaturalist Observations',
      descInatLive: 'Verified field photos (2016–2026)',
      searchPlaceholder: 'Search forests, species, mountains, trails...',
      tabFilters: 'Filters',
      tabLocations: 'Places',
      tabSpecies: 'Species',
      tabStats: 'IFN6',
      btnResetShort: 'Reset',
      jumpPlaces: 'View places →',
      toggleSidebarHide: 'Collapse sidebar',
      toggleSidebarShow: 'Expand sidebar',
      basemapDark: 'Dark',
      basemapTopo: 'Topo',
      basemapSat: 'Satellite',
      mapHint: 'Click the map to inspect the DGT COS 2025 parcel',
      basemapTitle: 'Switch base map (Dark / Topo / Satellite)',
      btnMarkersOn: 'Markers',
      btnMarkersOff: 'No markers',
      legendTitle: 'Legend',
      legendMarkers: 'Forest Locations & Mountains',
      legendPheno: 'Foliage & Fruiting State',
      legendCos: 'Official WMS DGT COS 2025 v1 Colors',
      legEuc: 'Eucalyptus',
      legPine: 'Pine & Conifers',
      legDeciduous: 'Deciduous broadleaf',
      legMontado: 'Montado (Cork & Holm Oak)',
      legOrchard: 'Orchards & Carob',
      legFolYellow: 'Golden / Amber Foliage',
      legFolFallen: 'Fallen Leaves',
      legFlowering: 'Active Blooming',
      legFruiting: 'Ripe Fruit',
      legCosBroadleaf: 'Broadleaves',
      legCosConifer: 'Conifers',
      legCosMontado: 'Agroforestry',
      legCosOrchard: 'Orchard',
      inspectorTitle: 'DGT Land Parcel Information',
      lblPropName: 'Land Cover (N4):',
      lblPropCode: 'COS 2025 Code:',
      lblPropArea: 'Polygon Area:',
      lblPropCoords: 'Coordinates:',
      lblPropRegion: 'Nearest site:',
      btnZoomParcel: 'Zoom to Parcel',
      sourcesKicker: 'Transparency & Official Data',
      sourcesTitle: 'Official Data Sources & Phenological Methodology (2016–2026)',
      srcTitleCos: 'Land Cover Map (COS 2025 v1 & COS 2023)',
      srcTitleCpv: 'Vegetation Loss Cartography (CPV 2025–2026)',
      srcTitleIfn6: '6th National Forest Inventory (IFN6)',
      srcTitleInat: 'Citizen Science Network iNaturalist & Flora-On',
      srcTitlePheno: 'Autumn Foliage & Seasonal Flowering Tracker',
      srcTitleLneg: 'LNEG CRM2023 / SIORMINP, Potential Areas & MCE Caves',
      srcTitleOsm: 'Caves, Mines and Adits (OpenStreetMap)',
      srcEndpoint: 'Endpoint',
      srcLayer: 'Layer',
      srcProjection: 'Projection',
      srcPhenoTag: 'Phenology Model',
      srcPhenoYear: 'Bioclimatic Calibration',
      srcSnapshot: 'Snapshot',
      descDgtCpv: 'Continuous satellite monitoring of canopy loss and burned areas for the 2025–2026 hydrological year. Optional layer in the sidebar controls.',
      descLneg: 'In Minerals mode: EU critical and strategic raw-material occurrences (CRM2023), mineral potential areas (2022, geological potential only), and Maciço Calcário Estremenho caves/shafts.',
      descOsm: 'Crowdsourced cave entrances, mines, and abandoned mines from OpenStreetMap (ODbL). Data is incomplete; mines without an abandoned tag have unknown status.',
      btnUnderstand: 'Understood / Explore Map',
      detailNowHeading: 'Status in Selected Period',
      lblBoxFoliage: 'Autumn Foliage',
      lblBoxFlowering: 'Flowering',
      lblBoxFruiting: 'Fruit & Seeds',
      detailPhenoChart: 'Annual Phenology Calendar (12 Months)',
      chartLegend: '🌸 Bloom • 🌰 Fruit • 🍂 Golden Foliage • 🍁 Leaf Drop • 🪵 Bare Branches',
      detailTrailsHeading: 'Recommended Walking Trails',
      detailSpeciesLocationsHeading: 'Notable Locations for This Species',
      detailInatPhotos: 'Field Observations & Photos (iNaturalist)',
      btnRefreshInat: 'Refresh Photos',
      inatLoading: 'Loading iNaturalist observations...',
      detailSourcesSummary: 'Sources & notes',
      btnClose: 'Close',
      btnLocateMap: 'Center on Map',
      btnFilterSpeciesMap: 'Filter species on map',
      loadingLocations: 'Loading forests and autumn routes...',
      noResults: 'No locations or species found for these filters',
      walkScore: 'Autumn walk rating',
      elevation: 'Elevation',
      routePR: 'Walking Trail',
      statNationalTitle: '6th National Forest Inventory (IFN6)',
      statNationalDesc: 'Portugal features 3.2 million hectares of forest (35.8% of the mainland), complemented by 2.6 million ha of shrublands and pastures.',
      statLblCover: 'National Forest Cover',
      statLblEuc: 'Eucalyptus (26.2%)',
      statLblCork: 'Cork Oak / Montado (22.3%)',
      statLblPine: 'Maritime Pine (22.1%)',
      statSpeciesChartTitle: 'Species Share (IFN6 2019)',
      statRegionalTitle: 'Regional NUTS II Distribution',
      ariaMapMode: 'Map mode',
      ariaSidebarTabs: 'Sections',
      ariaPresets: 'Quick presets',
      ariaForestType: 'Filter by forest type',
      ariaPheno: 'Filter by phenology',
      ariaLegend: 'Map legend',
      ariaInspector: 'DGT parcel inspector',
      ariaClose: 'Close',
      ariaClearSearch: 'Clear search',
      ariaPrevMonth: 'Previous month',
      ariaNextMonth: 'Next month',
      ariaSheetHandle: 'Filters',
      ariaLocatePlace: 'Locate on map',
      ariaDismissHint: 'Dismiss hint'
    }
  };

  const CATEGORY_LABELS = {
    deciduous: { ru: 'Листопадный лес', pt: 'Folhosas caducifólias', en: 'Deciduous broadleaf' },
    pine: { ru: 'Сосновый / хвойный лес', pt: 'Pinhais & Resinosas', en: 'Pine & Conifers' },
    montado: { ru: 'Монтадо', pt: 'Montado', en: 'Montado' },
    eucalyptus: { ru: 'Эвкалиптовый лес', pt: 'Eucaliptal', en: 'Eucalyptus' },
    orchard_shrub: { ru: 'Сады и рожковые рощи', pt: 'Pomares & Alfarrobais', en: 'Orchards & Carob' },
    bloom_orchard: { ru: 'Цветущие сады', pt: 'Pomares em flor', en: 'Blossoming orchards' },
    evergreen_broadleaf: { ru: 'Вечнозелёные лиственные', pt: 'Folhosas perenifólias', en: 'Evergreen broadleaf' }
  };

  const IFN6_GROUP_NAMES = {
    quercus_deciduous: { ru: 'Листопадные дубы', pt: 'Carvalhos caducifólios', en: 'Deciduous oaks' },
    other_broadleaves: { ru: 'Прочие лиственные', pt: 'Outras folhosas', en: 'Other broadleaves' },
    other_conifers: { ru: 'Прочие хвойные', pt: 'Outras resinosas', en: 'Other conifers' },
    open_woodland_riparian: { ru: 'Редколесья и прибрежные леса', pt: 'Bosques abertos e galerias ripícolas', en: 'Open woodland & riparian' }
  };

  const MONTHS_SHORT = {
    ru: ['Янв', 'Фев', 'Мар', 'Апр', 'Май', 'Июн', 'Июл', 'Авг', 'Сен', 'Окт', 'Ноя', 'Дек'],
    pt: ['Jan', 'Fev', 'Mar', 'Abr', 'Mai', 'Jun', 'Jul', 'Ago', 'Set', 'Out', 'Nov', 'Dez'],
    en: ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec']
  };

  const MONTH_NAMES = {
    ru: ['01 • Январь', '02 • Февраль', '03 • Март', '04 • Апрель', '05 • Май', '06 • Июнь', '07 • Июль', '08 • Август', '09 • Сентябрь', '10 • Октябрь', '11 • Ноябрь', '12 • Декабрь'],
    pt: ['01 • Janeiro', '02 • Fevereiro', '03 • Março', '04 • Abril', '05 • Maio', '06 • Junho', '07 • Julho', '08 • Agosto', '09 • Setembro', '10 • Outubro', '11 • Novembro', '12 • Dezembro'],
    en: ['01 • January', '02 • February', '03 • March', '04 • April', '05 • May', '06 • June', '07 • July', '08 • August', '09 • September', '10 • October', '11 • November', '12 • December']
  };

  const ZONE_NAMES = {
    ru: { high_mountain: 'высокогорье', mid_mountain: 'среднегорье', lowland_coastal: 'равнины и побережье', south: 'юг' },
    pt: { high_mountain: 'alta montanha', mid_mountain: 'média montanha', lowland_coastal: 'planície e litoral', south: 'sul' },
    en: { high_mountain: 'high mountains', mid_mountain: 'mid-elevations', lowland_coastal: 'lowlands & coast', south: 'south' }
  };

  // =========================================================================
  // DGT COS Level 4 Exact CQL Code Mapping (Clean forest codes, excludes 6.1.1.1 Matos)
  // Note: COS 2.2.2.x classes are orchard *density/form* classes (low density, high density,
  // hedge), not crop types — COS cannot isolate almond or chestnut orchards. Only traditional
  // low-density orchards (2.2.2.1, flagged isForest in cosN4Translations) join the forest view.
  // =========================================================================
  const FOREST_TYPE_CODES = {
    eucalyptus: ['5.1.1.6'],
    pine: ['5.1.2.1', '5.1.2.2', '5.1.2.3', '4.1.2.1', '4.1.2.2', '4.2.2.1', '4.2.2.2'],
    deciduous: ['5.1.1.3', '5.1.1.4', '5.1.1.8', '4.1.1.3', '4.1.1.4', '4.2.1.3', '4.2.1.4'],
    montado: ['5.1.1.1', '5.1.1.2', '4.1.1.1', '4.1.1.2', '4.2.1.1', '4.2.1.2'],
    orchard_shrub: ['5.1.1.5', '2.2.2.1', '2.2.2.2', '2.2.2.3']
  };

  const codesCql = codes => (codes.length ? `cos25v1_n4_c IN ('${codes.join("', '")}')` : "cos25v1_n4_c = 'NONE'");

  const FOREST_TYPE_CQL = {
    all: "cos25v1_n1_c = '5' OR cos25v1_n1_c = '4' OR cos25v1_n4_c = '2.2.2.1'"
  };
  Object.keys(FOREST_TYPE_CODES).forEach(t => { FOREST_TYPE_CQL[t] = codesCql(FOREST_TYPE_CODES[t]); });

  // Quick presets shown as the top tabs; they only set the chips below, visibly
  const FILTER_PRESETS = {
    all: { types: [], phenos: [] },
    autumn_walk: { types: ['deciduous'], phenos: ['foliage_yellowing'] },
    blooming_fruiting: { types: [], phenos: ['flowering', 'fruiting'] }
  };

  const FILTER_STRINGS = {
    ru: {
      presetAll: 'все леса, без фильтров', presetAutumn: 'лиственные × жёлтая листва', presetBlooming: 'цветение + плоды',
      hint: 'Можно выбрать несколько. Фильтры из разных блоков сочетаются.',
      summary: (what, codes, locs) => `На карте: ${what} · ${codes} · мест: ${locs}`,
      allForests: 'все леса', codesAll: 'все лесные классы COS', codes: n => `классов COS: ${n}`, none: 'нет совпадений',
      comboTitle: 'Пересечение фильтров',
      comboDesc: (codes, sp) => `Подсвечены классы COS (${codes}), где оба условия выполняются для видов: ${sp}.`,
      comboEmpty: 'В выбранный период ни один картируемый вид не подходит под оба условия. Полигоны WMS скрыты, попробуйте другую декаду или ослабьте фильтр.',
      zone: ' В слое COS нет высот: участок подсвечен, если фаза наступила хотя бы в одной высотной зоне.'
    },
    pt: {
      presetAll: 'todas as florestas, sem filtros', presetAutumn: 'caducifólias × folhas amarelas', presetBlooming: 'floração + fruto',
      hint: 'Pode escolher vários. Os filtros de blocos diferentes combinam-se.',
      summary: (what, codes, locs) => `No mapa: ${what} · ${codes} · locais: ${locs}`,
      allForests: 'todas as florestas', codesAll: 'todas as classes florestais COS', codes: n => `classes COS: ${n}`, none: 'sem resultados',
      comboTitle: 'Combinação de filtros',
      comboDesc: (codes, sp) => `Destacadas as classes COS (${codes}) onde ambas as condições se cumprem para: ${sp}.`,
      comboEmpty: 'Neste período nenhuma espécie cartografável cumpre ambas as condições. Polígonos WMS ocultados; experimente outra década ou alivie o filtro.',
      zone: ' A COS não inclui altitude: o polígono é destacado se a fase ocorre em pelo menos uma faixa altitudinal.'
    },
    en: {
      presetAll: 'all forests, no filters', presetAutumn: 'deciduous × yellow leaves', presetBlooming: 'blooming + fruit',
      hint: 'Pick several. Filters from different blocks combine.',
      summary: (what, codes, locs) => `On the map: ${what} · ${codes} · places: ${locs}`,
      allForests: 'all forests', codesAll: 'all COS forest classes', codes: n => `COS classes: ${n}`, none: 'no matches',
      comboTitle: 'Combined filters',
      comboDesc: (codes, sp) => `Highlighting COS classes (${codes}) where both conditions hold for: ${sp}.`,
      comboEmpty: 'In this period no mappable species meets both conditions. WMS polygons hidden; try another ten-day period or loosen a filter.',
      zone: ' COS has no elevation data: a polygon is highlighted if the phase occurs in at least one altitude band.'
    }
  };

  function currentPeriodKey() {
    const decadeNum = state.decade === 'early' ? 1 : state.decade === 'mid' ? 2 : 3;
    return `${state.month}.${decadeNum}`;
  }

  // COS codes allowed by the chip filters, or null when no chip restricts the map
  function getActiveCodeSet() {
    const periodKey = currentPeriodKey();
    let typeCodes = null;
    if (state.forestTypes.size) {
      typeCodes = new Set();
      state.forestTypes.forEach(t => (FOREST_TYPE_CODES[t] || []).forEach(c => typeCodes.add(c)));
    }
    let phenoCodes = null;
    if (state.phenoStates.size) {
      phenoCodes = new Set();
      state.phenoStates.forEach(p => getMappedPhenoSpecies(p, periodKey).mapped.forEach(sp => sp.dgtCosCodes.forEach(c => phenoCodes.add(c))));
    }
    if (!typeCodes && !phenoCodes) return null;
    if (!typeCodes) return Array.from(phenoCodes);
    if (!phenoCodes) return Array.from(typeCodes);
    return Array.from(typeCodes).filter(c => phenoCodes.has(c));
  }

  // Mappable species that actually drive the highlighted polygons
  function getSpeciesBehindCodes(codes) {
    const periodKey = currentPeriodKey();
    return DATA.species.filter(sp =>
      DATA.isCosMappable(sp) &&
      sp.dgtCosCodes.some(c => codes.indexOf(c) !== -1) &&
      (!state.phenoStates.size || Array.from(state.phenoStates).some(p => speciesMatchesPheno(sp, p, periodKey)))
    );
  }

  // =========================================================================
  // Seasonal Summary Generator
  // =========================================================================
  function getSeasonalSummary(month, decade, lang) {
    const period = `${month}.${decade === 'early' ? 1 : decade === 'mid' ? 2 : 3}`;
    const titles = {
      ru: {
        '10.2': 'Середина октября в Португалии',
        '10.1': 'Начало октября в Португалии',
        '10.3': 'Конец октября в Португалии',
        '11.1': 'Начало ноября в Португалии',
        '11.2': 'Середина ноября (Сан-Мартинью)',
        '11.3': 'Конец ноября в Португалии'
      },
      pt: {
        '10.2': 'Meados de Outubro em Portugal',
        '10.1': 'Início de Outubro em Portugal',
        '10.3': 'Finais de Outubro em Portugal',
        '11.1': 'Início de Novembro em Portugal',
        '11.2': 'Meados de Novembro (São Martinho)',
        '11.3': 'Finais de Novembro em Portugal'
      },
      en: {
        '10.2': 'Mid-October in Portugal',
        '10.1': 'Early October in Portugal',
        '10.3': 'Late October in Portugal',
        '11.1': 'Early November in Portugal',
        '11.2': 'Mid-November (Saint Martin)',
        '11.3': 'Late November in Portugal'
      }
    };

    const descriptions = {
      ru: {
        '10.2': 'Пожелтение каштанов, буков и берёз набирает силу в высокогорьях Серра-да-Эштрела и Монтезинью (пик — в конце октября); одновременное цветение и созревание ягод земляничного дерева в Моншике; осыпание желудей в монтадо.',
        '10.1': 'Первые золотистые штрихи на высоких склонах Жереша и Монтезинью; сбор каштанов в Траз-уж-Монтиш; сбор шишек и зрелые смолистые сосняки.',
        '10.3': 'Максимальный багряно-медный навес на Rota das Faias в Мантейгаше; каштановые ярмарки; зрелые алые ягоды земляничника в Алгарве.',
        '11.1': 'Золотая листва спускается в предгорья (Бусаку, Сан-Мамеде); традиционный праздник жареных каштанов Магушту.',
        '11.2': 'Огненный ковер из опавших листьев на горных тропах; праздник Сан-Мартинью; активный откорм свиней желудями (montanheira) в Алентежу.',
        '11.3': 'Листопад завершается на севере; зеленое великолепие вечнозеленых лесов монтадо и сосновых боров.'
      },
      pt: {
        '10.2': 'Amarelecimento em curso nos soutos, faiais e bidoeirais de altitude da Serra da Estrela e Montesinho (pico no final de outubro); floração e medronhos maduros em simultâneo em Monchique; queda da bolota nos montados.',
        '10.1': 'Primeiras tonalidades douradas nas encostas altas do Gerês e Montesinho; arranque da apanha da castanha em Trás-os-Montes; pinhais costeiros viçosos.',
        '10.3': 'Abóbada de cobre e âmbar na Rota das Faias de Manteigas; soutos transmontanos radiantes; medronhos vermelhos maduros nas encostas de Monchique.',
        '11.1': 'Cores de outono atingem as cotas médias e vales (Buçaco, Serra de São Mamede); aroma a castanhas assadas e festas tradicionais de Magusto.',
        '11.2': 'Época de São Martinho: tapetes dourados estendidos pelos trilhos; época de montanheira no Alentejo com abundância de bolota doce de sobreiro e azinheira.',
        '11.3': 'Conclusão da queda da folha nas serras nortenhas; contraste majestoso com a verdura perene dos montados e pinhais do litoral.'
      },
      en: {
        '10.2': 'Yellowing under way in high-elevation chestnut, beech and birch stands of Serra da Estrela & Montesinho (peak in late October); simultaneous flowering and red berries on strawberry trees in Monchique; acorn drop in the montado.',
        '10.1': 'First golden hues on the high ridges of Gerês and Montesinho; beginning of the sweet chestnut harvest in Trás-os-Montes; vibrant coastal pine woods.',
        '10.3': 'Fiery copper-amber canopy along the Rota das Faias in Manteigas; glowing chestnut groves; brilliant red ripe medronho berries in the Algarve hills.',
        '11.1': 'Autumn coloration descends to mid-elevations (Buçaco, Serra de São Mamede); traditional Magusto chestnut roasting festivals across the country.',
        '11.2': 'Saint Martin season: golden carpets spread across mountain footpaths; traditional montanheira grazing in Alentejo under abundant acorn fall.',
        '11.3': 'Leaf fall winds down in northern peaks; evergreen montados and maritime pines remain deep emerald.'
      }
    };

    if (!descriptions[lang][period]) {
      const monthObj = DATA.getPhenologyByMonth(month);
      const flCount = monthObj.flowering.length;
      const frCount = monthObj.fruiting.length;
      const monthName = MONTH_NAMES[lang][month - 1];

      return {
        title: `${monthName} • ${decade === 'early' ? '1–10' : decade === 'mid' ? '11–20' : '21–31'}`,
        desc: lang === 'ru'
          ? `В этом периоде цветут ${flCount} видов и плодоносят ${frCount} видов деревьев и кустарников Португалии.`
          : lang === 'pt'
          ? `Neste período encontram-se ${flCount} espécies em floração e ${frCount} espécies florestais em fase de frutificação em Portugal.`
          : `During this period, ${flCount} key species are blooming and ${frCount} are bearing ripe fruit across mainland Portugal.`
      };
    }

    return {
      title: titles[lang][period] || titles['pt'][period],
      desc: descriptions[lang][period] || descriptions['pt'][period]
    };
  }

  // =========================================================================
  // Helper: Compute Phenology & Autumn State for a Location
  // =========================================================================
  function foliageEmoji(st) {
    return st === 'evergreen' ? '🌿 ' : st === 'unknown' ? '❔ ' : '🍂 ';
  }

  function computeLocationStatus(loc, month, decade) {
    const decadeNum = decade === 'early' ? 1 : decade === 'mid' ? 2 : 3;
    const periodKey = `${month}.${decadeNum}`;

    if (periodKey !== locStatusCacheKey) {
      locStatusCacheKey = periodKey;
      locStatusCache.clear();
    }
    if (loc && loc.id && locStatusCache.has(loc.id)) {
      return locStatusCache.get(loc.id);
    }

    const locSpecies = (loc.speciesIds || [])
      .map(id => DATA.getSpeciesById(id))
      .filter(Boolean);

    const floweringSpecies = locSpecies.filter(s => s.phenology && s.phenology.floweringMonths.indexOf(month) !== -1);
    const fruitingSpecies = locSpecies.filter(s => s.phenology && s.phenology.fruitingMonths.indexOf(month) !== -1);

    const isFlowering = floweringSpecies.length > 0;
    const isFruiting = fruitingSpecies.length > 0;

    const deciduousSpecies = locSpecies.filter(s => s.leafType === 'deciduous' || s.category === 'deciduous');

    let dominantFoliage = {
      status: 'evergreen',
      color: '#2d6a4f',
      label: { ru: 'Вечнозеленый', pt: 'Perenifólio', en: 'Evergreen' }
    };

    // A place whose tree species are not documented must not claim to be evergreen
    if (locSpecies.length === 0) {
      dominantFoliage = {
        status: 'unknown',
        color: '#64748b',
        statuses: [],
        label: { ru: 'Нет данных о породах', pt: 'Sem dados de espécies', en: 'No species data' }
      };
    }

    if (deciduousSpecies.length > 0) {
      let highestRank = 0;
      let chosenStatus = null;
      // Every state present at the site, so e.g. "fallen" still matches a forest whose
      // birches are bare while its chestnuts are at peak colour
      const statuses = [];

      deciduousSpecies.forEach(sp => {
        const st = DATA.getAutumnStatus(sp, loc, periodKey);
        if (st) {
          if (statuses.indexOf(st.status) === -1) statuses.push(st.status);
          const rank = DATA.FOLIAGE_RANK[st.status] || 0;
          if (rank >= highestRank) {
            highestRank = rank;
            chosenStatus = st;
          }
        }
      });

      if (chosenStatus) {
        if (locSpecies.some(sp => sp.leafType === 'evergreen') && statuses.indexOf('evergreen') === -1) {
          statuses.push('evergreen');
        }
        dominantFoliage = Object.assign({}, chosenStatus, { statuses });
      }
    }

    const result = {
      isFlowering,
      isFruiting,
      floweringSpecies,
      fruitingSpecies,
      foliage: dominantFoliage,
      periodKey
    };
    if (loc && loc.id) {
      locStatusCache.set(loc.id, result);
    }
    return result;
  }

  // =========================================================================
  // Dynamic CQL Filter Generator (Calculates exact COS level 4 codes)
  // =========================================================================
  function calculateActiveCql() {
    // 1. If a specific species is chosen, that takes strict priority
    if (state.specificSpecies !== 'all') {
      const sp = DATA.getSpeciesById(state.specificSpecies);
      if (sp && sp.dgtCosCodes && sp.dgtCosCodes.length > 0) {
        if (sp.dgtCosCodes.length === 1) {
          return `cos25v1_n4_c = '${sp.dgtCosCodes[0]}'`;
        }
        return `cos25v1_n4_c IN ('${sp.dgtCosCodes.join("', '")}')`;
      }
    }

    // 2. Chip filters (forest types × phenology), intersected at COS-code level
    const codes = getActiveCodeSet();
    if (codes) return codesCql(codes);

    // 5. Default "all": Show ALL forests, montados and orchards (hide cities/roads)
    return FOREST_TYPE_CQL.all;
  }

  // =========================================================================
  // Filtering Logic (Locations & Species)
  // =========================================================================
  function matchForestType(itemCategories, dominantCat, filterType) {
    if (filterType === 'all') return true;

    const cats = Array.isArray(itemCategories) ? itemCategories.slice() : [itemCategories];
    if (dominantCat) cats.push(dominantCat);

    if (filterType === 'eucalyptus') return cats.indexOf('eucalyptus') !== -1;
    if (filterType === 'pine') return cats.indexOf('pine') !== -1;
    if (filterType === 'deciduous') return cats.indexOf('deciduous') !== -1;
    if (filterType === 'montado') return cats.indexOf('montado') !== -1 || cats.indexOf('evergreen_broadleaf') !== -1;
    if (filterType === 'orchard_shrub') return cats.indexOf('orchard_shrub') !== -1 || cats.indexOf('bloom_orchard') !== -1;

    return cats.indexOf(filterType) !== -1;
  }

  // Foliage states accepted by each phenology pill
  const PHENO_FOLIAGE_STATES = {
    foliage_yellowing: ['yellowing', 'peak_yellow'],
    foliage_fallen: ['fallen', 'falling'],
    foliage_green: ['green', 'evergreen']
  };

  function speciesMatchesPheno(sp, phenoState, periodKey) {
    if (phenoState === 'flowering') return sp.phenology.floweringMonths.indexOf(state.month) !== -1;
    if (phenoState === 'fruiting') return sp.phenology.fruitingMonths.indexOf(state.month) !== -1;
    const wanted = PHENO_FOLIAGE_STATES[phenoState];
    if (!wanted) return true;
    const nat = DATA.getNationalAutumnStatus(sp, periodKey);
    return nat.statuses.some(st => wanted.indexOf(st) !== -1);
  }

  // Species matching a phenology pill, split into those that can drive WMS polygons and
  // those without a COS class of their own (shown via markers/species list only).
  function getMappedPhenoSpecies(phenoState, periodKey) {
    const matching = DATA.species.filter(sp => speciesMatchesPheno(sp, phenoState, periodKey));
    return {
      all: matching,
      mapped: matching.filter(sp => DATA.isCosMappable(sp)),
      unmapped: matching.filter(sp => !DATA.isCosMappable(sp))
    };
  }

  function matchAnyForestType(cats, dominantCat) {
    return !state.forestTypes.size || Array.from(state.forestTypes).some(t => matchForestType(cats, dominantCat, t));
  }

  function matchAnyPhenology(statusObj) {
    return !state.phenoStates.size || Array.from(state.phenoStates).some(p => matchPhenology(statusObj, p));
  }

  function matchPhenology(statusObj, filterPheno) {
    if (filterPheno === 'all') return true;
    if (filterPheno === 'flowering') return statusObj.isFlowering;
    if (filterPheno === 'fruiting') return statusObj.isFruiting;

    const wanted = PHENO_FOLIAGE_STATES[filterPheno];
    if (!wanted) return true;
    const statuses = statusObj.foliage
      ? (statusObj.foliage.statuses || [statusObj.foliage.status])
      : ['green'];
    return statuses.some(st => wanted.indexOf(st) !== -1);
  }

  function getFilteredLocations() {
    const q = normSearch(state.searchQuery.trim());

    return DATA.locations.filter(loc => {
      // Specific species filter
      if (state.specificSpecies !== 'all') {
        if (!loc.speciesIds || loc.speciesIds.indexOf(state.specificSpecies) === -1) {
          return false;
        }
      }

      // Forest type filter
      if (!matchAnyForestType(loc.categories, loc.dominantCategory)) {
        return false;
      }

      // Phenology filter
      const status = computeLocationStatus(loc, state.month, state.decade);
      if (!matchAnyPhenology(status)) {
        return false;
      }

      // Search query (diacritic-insensitive across all languages)
      if (q) {
        const fields = [
          loc.names && loc.names.pt,
          loc.names && loc.names.en,
          loc.names && loc.names.ru,
          loc.region,
          loc.summary && loc.summary.pt,
          loc.summary && loc.summary.en,
          loc.summary && loc.summary.ru,
          loc.trails && loc.trails.pt,
          loc.trails && loc.trails.en,
          loc.trails && loc.trails.ru
        ];
        const matchesField = fields.some(v => v && normSearch(v).indexOf(q) !== -1);

        const matchesSpecies = !matchesField && (loc.speciesIds || []).some(id => {
          const sp = DATA.getSpeciesById(id);
          if (!sp) return false;
          return [
            sp.scientificName,
            sp.names && sp.names.pt,
            sp.names && sp.names.en,
            sp.names && sp.names.ru
          ].some(v => v && normSearch(v).indexOf(q) !== -1);
        });

        if (!matchesField && !matchesSpecies) {
          return false;
        }
      }

      return true;
    }).sort((a, b) => {
      // Golden-foliage filter: most colourful and best-rated walks first
      if (state.phenoStates.has('foliage_yellowing')) {
        const stA = computeLocationStatus(a, state.month, state.decade).foliage.status;
        const stB = computeLocationStatus(b, state.month, state.decade).foliage.status;
        const priority = { peak_yellow: 3, yellowing: 2, falling: 1, fallen: 0, green: -1, evergreen: -2 };
        const pA = Object.prototype.hasOwnProperty.call(priority, stA) ? priority[stA] : -3;
        const pB = Object.prototype.hasOwnProperty.call(priority, stB) ? priority[stB] : -3;
        const scoreDiff = pB - pA;
        if (scoreDiff !== 0) return scoreDiff;
        return (b.autumnWalkRating || 0) - (a.autumnWalkRating || 0);
      }
      return 0;
    });
  }

  function getFilteredSpecies() {
    const q = normSearch(state.searchQuery.trim());
    const decadeNum = state.decade === 'early' ? 1 : state.decade === 'mid' ? 2 : 3;
    const periodKey = `${state.month}.${decadeNum}`;

    return DATA.species.filter(sp => {
      if (state.specificSpecies !== 'all' && sp.id !== state.specificSpecies) {
        return false;
      }

      if (!matchAnyForestType(sp.category, null)) return false;

      const isFlowering = sp.phenology.floweringMonths.indexOf(state.month) !== -1;
      const isFruiting = sp.phenology.fruitingMonths.indexOf(state.month) !== -1;

      const phenoObj = { isFlowering, isFruiting, foliage: DATA.getNationalAutumnStatus(sp, periodKey) };
      if (!matchAnyPhenology(phenoObj)) {
        return false;
      }

      if (q) {
        const fields = [
          sp.scientificName,
          sp.names && sp.names.pt,
          sp.names && sp.names.en,
          sp.names && sp.names.ru,
          sp.descriptions && sp.descriptions.pt,
          sp.descriptions && sp.descriptions.en,
          sp.descriptions && sp.descriptions.ru
        ];
        if (!fields.some(v => v && normSearch(v).indexOf(q) !== -1)) {
          return false;
        }
      }

      return true;
    });
  }

  // =========================================================================
  // Leaflet Map Initialization with Esri Dark Gray (Free, No API Key)
  // =========================================================================
  function initMap() {
    const mapElement = document.getElementById('map');
    if (!mapElement) return;

    map = L.map('map', {
      center: [39.65, -8.0],
      zoom: 7,
      zoomControl: true,
      attributionControl: true
    });

    // 1. Esri World Dark Gray Canvas (Default: 100% Free, No Watermark, No API Key)
    const esriDarkBase = L.tileLayer(
      'https://server.arcgisonline.com/ArcGIS/rest/services/Canvas/World_Dark_Gray_Base/MapServer/tile/{z}/{y}/{x}',
      {
        attribution: 'Tiles &copy; Esri, DeLorme, NAVTEQ',
        maxZoom: 16
      }
    );

    const esriDarkRef = L.tileLayer(
      'https://server.arcgisonline.com/ArcGIS/rest/services/Canvas/World_Dark_Gray_Reference/MapServer/tile/{z}/{y}/{x}',
      {
        pane: 'overlayPane',
        opacity: 0.7,
        maxZoom: 16
      }
    );

    // 2. Esri World Topographic Map (Works on file:// without Referer 403 block, unlike tile.openstreetmap.org)
    const esriTopoBase = L.tileLayer(
      'https://server.arcgisonline.com/ArcGIS/rest/services/World_Topo_Map/MapServer/tile/{z}/{y}/{x}',
      {
        attribution: 'Tiles &copy; Esri &mdash; Esri, DeLorme, NAVTEQ, TomTom, Intermap, iPC, USGS, FAO, NPS, NRCAN, GeoBase, IGN, Kadaster NL, Ordnance Survey, METI',
        maxZoom: 19
      }
    );

    // 3. Esri World Imagery (Satellite) + Reference Labels
    const esriSatBase = L.tileLayer(
      'https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
      {
        attribution: 'Source: Esri, Maxar, Earthstar Geographics',
        maxZoom: 19
      }
    );

    baseTileLayers = [
      { name: '🗺️ Esri Dark Gray', layers: [esriDarkBase, esriDarkRef] },
      { name: '⛰️ Esri Topo Map', layers: [esriTopoBase] },
      { name: '🛰️ Esri Satellite', layers: [esriSatBase, esriDarkRef] }
    ];

    // Add default Esri Dark Base & Reference
    esriDarkBase.addTo(map);
    esriDarkRef.addTo(map);

    // DGT COS 2025 WMS / overview layer
    updateWmsLayer();

    // Layer groups for markers
    locationsLayerGroup = L.layerGroup().addTo(map);
    inatLayerGroup = L.layerGroup().addTo(map);

    // Click on map to inspect official DGT COS 2025 polygon
    map.on('click', onMapClick);

    // Responsive zoom style + switch between instant COS overview (<= Z8) and live WMS (>= Z9)
    map.on('zoomend', () => {
      updateMarkerZoomStyle();
      if (state.wmsEnabled && state.mapMode === 'forests' && !cosOverviewFailed && calculateActiveCql() === FOREST_TYPE_CQL.all) {
        if ((map.getZoom() <= COS_OVERVIEW_MAX_ZOOM) !== lastWmsZoomWasOverview) {
          updateWmsLayer();
        }
      }
    });
    updateMarkerZoomStyle();

    // Defer live iNaturalist fetch off the critical startup path
    if (state.inatLiveEnabled) {
      scheduleInitialInatLoad();
    }
  }

  function scheduleInitialInatLoad() {
    const run = () => {
      if (state.inatLiveEnabled && state.mapMode === 'forests') {
        loadInatObservations();
      }
    };
    if (typeof window.requestIdleCallback === 'function') {
      window.requestIdleCallback(run, { timeout: 1200 });
    } else {
      setTimeout(run, 150);
    }
  }

  function setWmsLoadingState(isLoading) {
    const explainer = document.getElementById('active-layer-explainer');
    if (explainer) explainer.classList.toggle('wms-loading', !!isLoading);
  }

  function updateMarkerZoomStyle() {
    if (!map) return;
    const zoom = map.getZoom();
    const mapEl = map.getContainer();
    mapEl.classList.remove('map-zoom-far', 'map-zoom-mid', 'map-zoom-close');
    if (zoom <= 7) {
      mapEl.classList.add('map-zoom-far');
    } else if (zoom <= 9) {
      mapEl.classList.add('map-zoom-mid');
    } else {
      mapEl.classList.add('map-zoom-close');
    }
  }

  function getBaseMapName(idx, lang) {
    const s = UI_STRINGS[lang] || UI_STRINGS.ru;
    if (idx === 0) return s.basemapDark;
    if (idx === 1) return s.basemapTopo;
    return s.basemapSat;
  }

  function cycleBaseMap() {
    if (!map || baseTileLayers.length === 0) return;

    // Remove current base layers
    const current = baseTileLayers[state.baseMapIndex];
    current.layers.forEach(l => map.removeLayer(l));

    // Next base map
    state.baseMapIndex = (state.baseMapIndex + 1) % baseTileLayers.length;
    const next = baseTileLayers[state.baseMapIndex];
    next.layers.forEach(l => l.addTo(map));

    // Keep WMS/overview overlays on top (CPV above COS)
    if (cosOverviewLayer && map.hasLayer(cosOverviewLayer)) {
      cosOverviewLayer.bringToFront();
    }
    if (wmsLayer && map.hasLayer(wmsLayer)) {
      wmsLayer.bringToFront();
    }
    if (cpvLayer && map.hasLayer(cpvLayer)) {
      cpvLayer.bringToFront();
    }

    const btnText = document.getElementById('txt-btn-basemap');
    if (btnText) btnText.textContent = getBaseMapName(state.baseMapIndex, state.lang);
  }

  // =========================================================================
  // Official DGT WMS Layer Management with Exact CQL Filtering
  // =========================================================================
  function updateWmsLayer() {
    if (!map) return;
    if (state.mapMode === 'minerals') return;

    const cql = calculateActiveCql();

    if (!state.wmsEnabled) {
      if (cosOverviewLayer && map.hasLayer(cosOverviewLayer)) {
        map.removeLayer(cosOverviewLayer);
      }
      if (wmsLayer) {
        map.removeLayer(wmsLayer);
        wmsLayer = null;
        lastWmsCql = null;
      }
      setWmsLoadingState(false);
      updateActiveLayerExplainer();
      return;
    }

    const isDefaultAll = cql === FOREST_TYPE_CQL.all;
    const useOverview = !cosOverviewFailed && isDefaultAll && map.getZoom() <= COS_OVERVIEW_MAX_ZOOM;
    lastWmsZoomWasOverview = useOverview;

    if (useOverview) {
      if (wmsLayer && map.hasLayer(wmsLayer)) {
        map.removeLayer(wmsLayer);
      }
      setWmsLoadingState(false);
      if (!cosOverviewLayer) {
        cosOverviewLayer = L.imageOverlay(COS_OVERVIEW_URL, PORTUGAL_WMS_BOUNDS, {
          opacity: state.wmsOpacity,
          interactive: false,
          alt: ''
        });
        cosOverviewLayer.on('error', () => {
          cosOverviewFailed = true;
          updateWmsLayer();
        });
      }
      cosOverviewLayer.setOpacity(state.wmsOpacity);
      if (!map.hasLayer(cosOverviewLayer)) {
        cosOverviewLayer.addTo(map);
      }
      if (cpvLayer && map.hasLayer(cpvLayer)) cpvLayer.bringToFront();
      updateActiveLayerExplainer();
      return;
    }

    // Filtered views or zoom >= 9 use live DGT WMS. Keep the overview image only
    // briefly when zooming into the unfiltered default view so the screen stays painted.
    if (!isDefaultAll && cosOverviewLayer && map.hasLayer(cosOverviewLayer)) {
      map.removeLayer(cosOverviewLayer);
    }

    if (!wmsLayer) {
      wmsLayer = L.tileLayer.wms(DATA.wmsConfig.url, {
        layers: 'COS-S2:cos2025v1-s2',
        format: 'image/png8',
        transparent: true,
        version: '1.1.1',
        opacity: state.wmsOpacity,
        maxZoom: 19,
        bounds: PORTUGAL_WMS_BOUNDS,
        updateWhenIdle: true,
        updateWhenZooming: false,
        CQL_FILTER: cql,
        attribution: 'Oficial DGT (Direção-Geral do Território COS 2025v1)'
      });
      wmsLayer.on('loading', () => setWmsLoadingState(true));
      wmsLayer.on('load', () => {
        setWmsLoadingState(false);
        if (cosOverviewLayer && map && map.hasLayer(cosOverviewLayer) && (map.getZoom() > COS_OVERVIEW_MAX_ZOOM || lastWmsCql !== FOREST_TYPE_CQL.all)) {
          map.removeLayer(cosOverviewLayer);
        }
      });
      lastWmsCql = cql;
      wmsLayer.addTo(map);
    } else {
      wmsLayer.setOpacity(state.wmsOpacity);
      if (!map.hasLayer(wmsLayer)) {
        wmsLayer.addTo(map);
      }
      if (cql !== lastWmsCql) {
        wmsLayer.setParams({ CQL_FILTER: cql });
        lastWmsCql = cql;
      }
    }

    if (cpvLayer && map.hasLayer(cpvLayer)) cpvLayer.bringToFront();
    updateActiveLayerExplainer();
  }

  function updateCpvLayer() {
    if (!map) return;
    if (state.mapMode === 'minerals') return;

    if (!state.cpvEnabled) {
      if (cpvLayer) {
        map.removeLayer(cpvLayer);
        cpvLayer = null;
      }
      return;
    }

    if (!cpvLayer) {
      const cpvCfg = (DATA.wmsConfig.layers && DATA.wmsConfig.layers.cpv2026) || { id: 'DRFloresta:CPV' };
      cpvLayer = L.tileLayer.wms(DATA.wmsConfig.url, {
        layers: cpvCfg.id,
        format: 'image/png8',
        transparent: true,
        version: '1.1.1',
        opacity: 0.78,
        maxZoom: 19,
        bounds: PORTUGAL_WMS_BOUNDS,
        updateWhenIdle: true,
        updateWhenZooming: false,
        attribution: 'DGT DRFloresta:CPV (2025–2026)'
      }).addTo(map);
    } else if (!map.hasLayer(cpvLayer)) {
      cpvLayer.addTo(map);
    }
    cpvLayer.bringToFront();
  }

  // =========================================================================
  // DGT COS Level 4 Parcel Translation & Inspector Formatting
  // =========================================================================
  // Official Google Maps URL scheme; opens the Maps app on phones
  function googleMapsUrl(lat, lng) {
    return `https://www.google.com/maps/search/?api=1&query=${Number(lat).toFixed(6)},${Number(lng).toFixed(6)}`;
  }

  function googleMapsLabel() {
    return state.lang === 'ru' ? 'Открыть в Google Maps' : state.lang === 'pt' ? 'Abrir no Google Maps' : 'Open in Google Maps';
  }

  function setInspectorMapsLink(latlng) {
    const link = document.getElementById('btn-gmaps-parcel');
    const label = document.getElementById('txt-btn-gmaps-parcel');
    if (link && latlng) link.href = googleMapsUrl(latlng.lat, latlng.lng);
    if (label) label.textContent = googleMapsLabel();
  }

  function getParcelTranslation(code, rawLabel) {
    if (!code) return { name: rawLabel || 'N/A', isForest: true, code: 'N/A' };
    const dict = DATA.cosN4Translations && DATA.cosN4Translations[code];
    if (dict) {
      const translated = dict[state.lang] || dict.pt || rawLabel;
      return {
        name: translated,
        isForest: dict.isForest,
        code: code,
        pt: dict.pt,
        en: dict.en,
        ru: dict.ru
      };
    }
    const isForest = code.startsWith('5.') || code.startsWith('4.');
    return { name: rawLabel || code, isForest: isForest, code: code };
  }

  function renderInspectedParcel(p, latlng) {
    const inspector = document.getElementById('parcel-inspector');
    const nameEl = document.getElementById('val-parcel-name');
    const codeEl = document.getElementById('val-parcel-code');
    const areaEl = document.getElementById('val-parcel-area');
    const coordsEl = document.getElementById('val-parcel-coords');
    const regionEl = document.getElementById('val-parcel-region');
    const statusBadge = document.getElementById('inspector-status-badge');
    const zoomBtn = document.getElementById('btn-zoom-parcel');

    if (!inspector) return;
    inspector.classList.remove('hidden');

    const code = p.cos25v1_n4_c || p.cos25v1_n3_c || '';
    const rawLabel = p.cos25v1_n4_l || p.cos25v1_n3_l || '';
    const info = getParcelTranslation(code, rawLabel);

    if (nameEl) {
      if (!info.isForest) {
        const prefix = t3('Нелесной участок: ', 'Parcela não florestal: ', 'Non-forest parcel: ');
        nameEl.innerHTML = `<span style="color:#fbbf24; font-weight:700;">${escapeHtml(prefix)}</span>${escapeHtml(info.name)}`;
      } else {
        nameEl.textContent = info.name;
      }
    }

    if (codeEl) codeEl.textContent = info.code;

    if (areaEl) {
      const locale = state.lang === 'ru' ? 'ru-RU' : state.lang === 'pt' ? 'pt-PT' : 'en-GB';
      const ha = p.Area_ha != null && Number.isFinite(Number(p.Area_ha))
        ? `${Number(p.Area_ha).toLocaleString(locale, { maximumFractionDigits: 2 })} ha`
        : 'N/A';
      areaEl.textContent = ha;
    }

    if (coordsEl && latlng) {
      coordsEl.textContent = `${latlng.lat.toFixed(4)}° N, ${Math.abs(latlng.lng).toFixed(4)}° W`;
    }

    if (statusBadge) {
      statusBadge.classList.remove('badge-forest', 'badge-nonforest');
      if (info.isForest) {
        statusBadge.classList.add('badge-forest');
        statusBadge.textContent = t3('Лесной фонд DGT', 'Floresta DGT', 'DGT Forest Land');
      } else {
        statusBadge.classList.add('badge-nonforest');
        statusBadge.textContent = t3('Нелесной участок', 'Solo Não Florestal', 'Non-Forest Parcel');
      }
    }

    let nearestLocName = 'Portugal Continental';
    if (latlng) {
      let minKm = Infinity;
      DATA.locations.forEach(loc => {
        const km = haversineKm(latlng.lat, latlng.lng, loc.lat, loc.lng);
        if (km < minKm) {
          minKm = km;
          const locName = loc.names[state.lang] || loc.names.pt;
          const kmLabel = `~${Math.round(km)} km`;
          nearestLocName = loc.region ? `${kmLabel} — ${locName} (${loc.region})` : `${kmLabel} — ${locName}`;
        }
      });
    }
    if (regionEl) regionEl.textContent = nearestLocName;
    if (zoomBtn) zoomBtn.classList.remove('hidden');
  }

  // =========================================================================
  // Click-to-Inspect DGT COS 2025 Polygon (GetFeatureInfo)
  // =========================================================================
  function onMapClick(e) {
    if (!map) return;
    collapseSheetOnMobile();
    // COS land-cover parcels are a forests-mode feature
    if (state.mapMode === 'minerals') return;
    const hintEl = document.getElementById('map-hint-instruction');
    if (hintEl) hintEl.classList.add('hidden');

    if (parcelAbort) { parcelAbort.abort(); parcelAbort = null; }
    const reqId = ++parcelReqId;
    const ctrl = typeof AbortController === 'function' ? new AbortController() : null;
    parcelAbort = ctrl;

    // Query a small window centred on the click. Leaflet draws in Web Mercator while the request
    // is EPSG:4326; with a whole-viewport bbox the linear pixel→latitude mapping drifts by
    // several km at national zoom levels and returns the wrong parcel.
    const R = 5;
    const point = map.latLngToContainerPoint(e.latlng);
    const sw = map.containerPointToLatLng([point.x - R, point.y + R]);
    const ne = map.containerPointToLatLng([point.x + R, point.y - R]);

    const bbox = `${sw.lng},${sw.lat},${ne.lng},${ne.lat}`;
    const width = 2 * R + 1;
    const height = 2 * R + 1;
    const x = R;
    const y = R;

    const getFeatureInfoUrl =
      `${DATA.wmsConfig.url}?` +
      `SERVICE=WMS&VERSION=1.1.1&REQUEST=GetFeatureInfo&` +
      `LAYERS=COS-S2:cos2025v1-s2&QUERY_LAYERS=COS-S2:cos2025v1-s2&` +
      `SRS=EPSG:4326&BBOX=${bbox}&WIDTH=${width}&HEIGHT=${height}&` +
      `X=${x}&Y=${y}&INFO_FORMAT=application/json`;

    const inspector = document.getElementById('parcel-inspector');
    const nameEl = document.getElementById('val-parcel-name');
    const coordsEl = document.getElementById('val-parcel-coords');
    const zoomBtn = document.getElementById('btn-zoom-parcel');

    if (inspector) inspector.classList.remove('hidden');
    if (nameEl) nameEl.textContent = t3('Запрос к серверу DGT...', 'A consultar DGT...', 'Querying DGT server...');
    if (coordsEl) coordsEl.textContent = `${e.latlng.lat.toFixed(4)}° N, ${Math.abs(e.latlng.lng).toFixed(4)}° W`;
    if (zoomBtn) zoomBtn.classList.add('hidden');
    setInspectorMapsLink(e.latlng);

    fetch(getFeatureInfoUrl, ctrl ? { signal: ctrl.signal } : undefined)
      .then(res => res.json())
      .then(json => {
        if (reqId !== parcelReqId || state.mapMode === 'minerals') return;
        if (json && json.features && json.features.length > 0) {
          const feat = json.features[0];
          const p = feat.properties || {};

          if (highlightParcelLayer) {
            map.removeLayer(highlightParcelLayer);
          }
          highlightParcelLayer = L.geoJSON(feat, {
            style: {
              color: '#f59e0b',
              weight: 2.5,
              fillColor: '#fbbf24',
              fillOpacity: 0.35,
              dashArray: '3, 4'
            }
          }).addTo(map);

          state.inspectedParcel = { feature: feat, latlng: e.latlng };
          renderInspectedParcel(p, e.latlng);
        } else {
          state.inspectedParcel = null;
          const statusBadge = document.getElementById('inspector-status-badge');
          if (statusBadge) {
            statusBadge.classList.remove('badge-forest', 'badge-nonforest');
            statusBadge.textContent = 'DGT COS 2025v1';
          }
          if (nameEl) {
            nameEl.textContent = t3(
              'Вне классификации DGT / Водная поверхность',
              'Sem polígono DGT COS neste ponto / Água',
              'No DGT COS polygon at this point / Water'
            );
          }
          const codeEl = document.getElementById('val-parcel-code');
          const areaEl = document.getElementById('val-parcel-area');
          const regionEl = document.getElementById('val-parcel-region');
          if (codeEl) codeEl.textContent = '—';
          if (areaEl) areaEl.textContent = '—';
          if (regionEl) regionEl.textContent = 'Portugal Continental';
          if (zoomBtn) zoomBtn.classList.add('hidden');

          if (highlightParcelLayer) {
            map.removeLayer(highlightParcelLayer);
            highlightParcelLayer = null;
          }
        }
      })
      .catch(err => {
        if (err && err.name === 'AbortError') return;
        if (reqId !== parcelReqId) return;
        // Never invent a parcel class or area when the DGT server cannot be reached
        console.warn('GetFeatureInfo issue:', err);
        state.inspectedParcel = null;
        if (nameEl) {
          nameEl.textContent = t3(
            'Сервер DGT недоступен — данные участка не получены',
            'Servidor DGT indisponível — sem dados da parcela',
            'DGT server unavailable — no parcel data received'
          );
        }
        const statusBadge = document.getElementById('inspector-status-badge');
        if (statusBadge) {
          statusBadge.classList.remove('badge-forest', 'badge-nonforest');
          statusBadge.textContent = 'DGT COS 2025v1';
        }
        ['val-parcel-code', 'val-parcel-area', 'val-parcel-region'].forEach(id => {
          const el = document.getElementById(id);
          if (el) el.textContent = '—';
        });
        if (zoomBtn) zoomBtn.classList.add('hidden');
        if (highlightParcelLayer) {
          map.removeLayer(highlightParcelLayer);
          highlightParcelLayer = null;
        }
      });
  }

  // =========================================================================
  // Informative Map Markers Rendering
  // =========================================================================
  function renderLocationMarkers() {
    if (!map || !locationsLayerGroup) return;

    locationsLayerGroup.clearLayers();
    Object.keys(locationMarkers).forEach(k => delete locationMarkers[k]);

    if (!state.markersVisible) {
      renderLocationsList(getFilteredLocations());
      return;
    }

    const filtered = getFilteredLocations();

    filtered.forEach(loc => {
      const status = computeLocationStatus(loc, state.month, state.decade);

      let badgeClass = '';
      let emoji = '🌲';
      let eventText = '';

      if (status.foliage && (status.foliage.status === 'yellowing' || status.foliage.status === 'peak_yellow')) {
        badgeClass = 'pill-yellowing';
        emoji = '🍂';
        eventText = status.foliage.status === 'peak_yellow'
          ? t3('Золотой пик', 'Pico de ouro', 'Golden peak')
          : t3('Желтеет', 'A amarelar', 'Yellowing');
      } else if (status.foliage && status.foliage.status === 'falling') {
        emoji = '🍁';
        eventText = t3('Листопад', 'Queda de folha', 'Leaf drop');
      } else if (status.foliage && status.foliage.status === 'fallen') {
        emoji = '🪵';
        eventText = t3('Листья опали', 'Folhas no solo', 'Fallen leaves');
      } else if (status.isFlowering) {
        badgeClass = 'pill-blooming';
        emoji = '🌸';
        const flSpecies = status.floweringSpecies.map(sp => sp.names[state.lang] || sp.names.pt).slice(0, 2).join(', ');
        eventText = `${t3('Цветёт', 'Floração', 'Blooming')}: ${flSpecies}`;
      } else if (status.isFruiting) {
        badgeClass = 'pill-fruiting';
        emoji = '🌰';
        const frSpecies = status.fruitingSpecies.map(sp => sp.names[state.lang] || sp.names.pt).slice(0, 2).join(', ');
        eventText = `${t3('Плоды', 'Fruto', 'Fruiting')}: ${frSpecies}`;
      } else {
        eventText = loc.elevationM ? `${loc.elevationM}m` : loc.region;
      }

      const shortName = (loc.names[state.lang] || loc.names.pt).split('(')[0].trim();

      const pillHtml = `
        <div class="custom-marker-pill ${badgeClass}">
          <span>${emoji}</span>
          <span class="marker-pill-name">${escapeHtml(shortName)}</span>
          ${eventText ? `<span class="marker-pill-event">(${escapeHtml(eventText)})</span>` : ''}
        </div>
      `;

      const icon = L.divIcon({
        html: pillHtml,
        className: 'leaflet-custom-pill-wrapper',
        iconSize: [0, 0],
        iconAnchor: [0, 0],
        popupAnchor: [0, -14]
      });

      const marker = L.marker([loc.lat, loc.lng], { icon: icon });

      const fullTitle = loc.names[state.lang] || loc.names.pt;
      const walkScore = loc.autumnWalkRating ? `⭐ ${loc.autumnWalkRating}/5` : '';
      const foliageLbl = status.foliage ? status.foliage.label[state.lang] : '';

      const tooltipContent = `${escapeHtml(fullTitle)}${eventText ? ' • ' + escapeHtml(eventText) : ''}`;
      marker.bindTooltip(tooltipContent, {
        direction: 'top',
        offset: [0, -14],
        opacity: 0.95,
        className: 'custom-leaflet-tooltip'
      });

      marker.bindPopup(() => `
        <div class="custom-popup-content">
          <h4 class="custom-popup-title">${escapeHtml(fullTitle)}</h4>
          <p class="custom-popup-sub">${escapeHtml(loc.region)} • ${loc.elevationM}m ${walkScore ? '• ' + walkScore : ''}</p>
          <div style="margin: 6px 0; font-size: 0.76rem; color: #d8f3dc;">
            <strong>${foliageIcon(status.foliage.status)}${escapeHtml(foliageLbl)}</strong>
            ${status.isFlowering ? '<br>🌸 ' + t3('Идет цветение: ', 'Floração: ', 'Blooming: ') + escapeHtml(status.floweringSpecies.map(sp => sp.names[state.lang] || sp.names.pt).join(', ')) : ''}
            ${status.isFruiting ? '<br>🌰 ' + t3('Спелые плоды: ', 'Fruto: ', 'Fruiting: ') + escapeHtml(status.fruitingSpecies.map(sp => sp.names[state.lang] || sp.names.pt).join(', ')) : ''}
          </div>
          <button class="custom-popup-btn" onclick="window.florestasApp.openLocationModal('${escapeHtml(loc.id)}')">
            ${t3('Подробно & Маршруты', 'Ver Detalhes & Trilhos', 'View Details & Trails')}
          </button>
          <a class="popup-gmaps-link" href="${googleMapsUrl(loc.lat, loc.lng)}" target="_blank" rel="noopener">📍 ${googleMapsLabel()} ↗</a>
        </div>
      `);
      marker.addTo(locationsLayerGroup);

      locationMarkers[loc.id] = marker;
    });

    renderLocationsList(filtered);
  }

  // =========================================================================
  // Active Phenomenon Breakdown Generator (What is Blooming/Fruiting/Yellowing)
  // =========================================================================
  function renderActivePhenomenonCard() {
    const container = document.getElementById('container-active-phenomenon');
    const periodTag = document.getElementById('tag-active-period');

    if (!container) return;

    const decadeNum = state.decade === 'early' ? 1 : state.decade === 'mid' ? 2 : 3;
    const periodKey = `${state.month}.${decadeNum}`;

    if (periodTag) {
      periodTag.textContent = `${MONTHS_SHORT[state.lang][state.month - 1]} ${decadeNum === 1 ? '1–10' : decadeNum === 2 ? '11–20' : '21–31'}`;
    }

    const fruitingSpecies = DATA.species.filter(s => s.phenology.fruitingMonths.indexOf(state.month) !== -1);
    const floweringSpecies = DATA.species.filter(s => s.phenology.floweringMonths.indexOf(state.month) !== -1);
    const deciduousSpecies = DATA.species.filter(s => s.leafType === 'deciduous');

    const s = UI_STRINGS[state.lang];
    const habitatOnlyHint = t3(
      'Нет отдельного класса COS (показаны местообитания)',
      'Sem classe COS própria (mostram-se habitats)',
      'No dedicated COS class (shows habitats)'
    );

    const shortName = sp => (sp.names[state.lang] || sp.names.pt).split('(')[0].trim();
    const proxyBadge = sp => (!DATA.isCosMappable(sp) ? ` <span class="proxy-hint" title="${escapeHtml(habitatOnlyHint)}">◦</span>` : '');

    let html = '';

    // 1. Fruiting section
    if (fruitingSpecies.length > 0) {
      html += `
        <div class="active-pheno-section">
          <div class="active-pheno-section-title">${s.sectionFruiting}</div>
          <div class="active-pheno-pills-row">
            ${fruitingSpecies.map(sp => {
              const detail = sp.phenomenonDetails && sp.phenomenonDetails.fruiting ? sp.phenomenonDetails.fruiting[state.lang] : '';
              const isSelected = state.specificSpecies === sp.id;
              const tip = !DATA.isCosMappable(sp) ? `${detail ? detail + ' — ' : ''}${habitatOnlyHint}` : detail;
              return `
                <button type="button" class="active-species-pill ${isSelected ? 'selected' : ''}" onclick="window.florestasApp.filterBySpecies('${sp.id}')" title="${escapeHtml(tip)}">
                  <span aria-hidden="true">${sp.icon || '🌰'}</span>
                  <span><strong>${escapeHtml(shortName(sp))}</strong>${proxyBadge(sp)}</span>
                </button>
              `;
            }).join('')}
          </div>
        </div>
      `;
    }

    // 2. Flowering section
    if (floweringSpecies.length > 0) {
      html += `
        <div class="active-pheno-section">
          <div class="active-pheno-section-title" style="color: #f472b6;">${s.sectionFlowering}</div>
          <div class="active-pheno-pills-row">
            ${floweringSpecies.map(sp => {
              const detail = sp.phenomenonDetails && sp.phenomenonDetails.flowering ? sp.phenomenonDetails.flowering[state.lang] : '';
              const isSelected = state.specificSpecies === sp.id;
              const tip = !DATA.isCosMappable(sp) ? `${detail ? detail + ' — ' : ''}${habitatOnlyHint}` : detail;
              return `
                <button type="button" class="active-species-pill pill-blooming ${isSelected ? 'selected' : ''}" onclick="window.florestasApp.filterBySpecies('${sp.id}')" title="${escapeHtml(tip)}">
                  <span aria-hidden="true">🌸</span>
                  <span><strong>${escapeHtml(shortName(sp))}</strong>${proxyBadge(sp)}</span>
                </button>
              `;
            }).join('')}
          </div>
        </div>
      `;
    }

    // 3. Foliage section (Autumn / Winter)
    if (deciduousSpecies.length > 0) {
      const shortFolStatus = st => {
        if (st === 'peak_yellow') return t3('пик', 'pico', 'peak');
        if (st === 'yellowing') return t3('желтеет', 'amarelo', 'yellow');
        if (st === 'falling') return t3('опадает', 'queda', 'drop');
        if (st === 'fallen') return t3('опала', 'nua', 'bare');
        return t3('зел.', 'verde', 'green');
      };
      html += `
        <div class="active-pheno-section">
          <div class="active-pheno-section-title" style="color: #fbbf24;">${s.sectionFoliage}</div>
          <div class="active-pheno-pills-row">
            ${deciduousSpecies.map(sp => {
              const fol = DATA.getNationalAutumnStatus(sp, periodKey);
              const zoneDetail = (fol ? fol.byZone.map(z => `${ZONE_NAMES[state.lang][z.zone]}: ${z.label[state.lang]}`).join('\n') : '') +
                (!DATA.isCosMappable(sp) ? `\n${habitatOnlyHint}` : '');
              const isSelected = state.specificSpecies === sp.id;
              const fIcon = fol ? foliageIcon(fol.status).trim() : '🌿';
              const tag = fol ? shortFolStatus(fol.status) : '';
              return `
                <button type="button" class="active-species-pill ${isSelected ? 'selected' : ''}" onclick="window.florestasApp.filterBySpecies('${sp.id}')" title="${escapeHtml(zoneDetail)}">
                  <span aria-hidden="true">${fIcon}</span>
                  <span><strong>${escapeHtml(shortName(sp))}</strong>${proxyBadge(sp)}${tag ? ` <span class="pill-fol-tag">${escapeHtml(tag)}</span>` : ''}</span>
                </button>
              `;
            }).join('')}
          </div>
        </div>
      `;
    }

    container.innerHTML = html;
  }

  // =========================================================================
  // Live iNaturalist Observations
  // =========================================================================
  function renderInatMarkers(results) {
    if (!inatLayerGroup) return;
    inatLayerGroup.clearLayers();

    results.forEach(obs => {
      if (!obs.geojson || !obs.geojson.coordinates) return;

      const lng = obs.geojson.coordinates[0];
      const lat = obs.geojson.coordinates[1];
      const rawPhoto = obs.photos && obs.photos[0] ? obs.photos[0].url.replace('square', 'medium') : '';
      const photoUrl = safeHttpUrl(rawPhoto);
      const obsUri = safeHttpUrl(obs.uri) || 'https://www.inaturalist.org/';
      const spName = obs.taxon ? obs.taxon.name : 'Plantae';
      const commonName = obs.taxon && obs.taxon.preferred_common_name ? obs.taxon.preferred_common_name : spName;
      const observer = obs.user ? obs.user.login : 'iNaturalist';
      const obsDate = obs.observed_on || '—';
      const placeGuess = obs.place_guess || 'Portugal';

      const inatIcon = L.divIcon({
        html: `
              <div class="inat-pin-dot">
                <span>📷</span>
              </div>
            `,
        className: 'inat-div-marker',
        iconSize: [0, 0],
        iconAnchor: [0, 0],
        popupAnchor: [0, -12]
      });

      const inatMarker = L.marker([lat, lng], { icon: inatIcon });
      inatMarker.bindPopup(() => `
            <div style="width: 220px; font-size: 0.78rem;">
              ${photoUrl ? `<img src="${escapeHtml(photoUrl)}" loading="lazy" decoding="async" style="width: 100%; height: 130px; object-fit: cover; border-radius: 6px; margin-bottom: 6px;" alt="${escapeHtml(spName)}">` : ''}
              <div style="font-weight: 700; color: #f4ede4; font-size: 0.88rem;">${escapeHtml(commonName)}</div>
              <div style="font-style: italic; color: #9eb5aa; font-size: 0.72rem; margin-bottom: 4px;">${escapeHtml(spName)}</div>
              <div style="color: #d8f3dc; font-size: 0.72rem;">📍 ${escapeHtml(placeGuess)}</div>
              <div style="color: #6b8277; font-size: 0.68rem; margin-top: 4px;">👤 @${escapeHtml(observer)} • 🗓️ ${escapeHtml(obsDate)}</div>
              <a href="${escapeHtml(obsUri)}" target="_blank" rel="noopener" style="display: inline-block; margin-top: 6px; font-size: 0.72rem; color: #f59e0b; font-weight: 600;">
                ${t3('Открыть в iNaturalist ↗', 'Ver no iNaturalist ↗', 'View on iNaturalist ↗')}
              </a>
            </div>
          `);
      inatMarker.addTo(inatLayerGroup);
    });

    inatLastCount = results.length;
    updateInatStatusLabel();
  }

  function loadInatObservations() {
    if (!map || !inatLayerGroup || !state.inatLiveEnabled || state.mapMode === 'minerals') return;

    if (inatMapAbort) { inatMapAbort.abort(); inatMapAbort = null; }
    const reqId = ++inatMapReqId;

    let taxonParam = '50868,121763,82689,82723,54227,1520309,56037,56038';
    if (state.specificSpecies !== 'all') {
      const selectedSp = DATA.getSpeciesById(state.specificSpecies);
      if (selectedSp && selectedSp.inatTaxonId) {
        taxonParam = String(selectedSp.inatTaxonId);
      }
    }

    const cached = inatMapCache.get(taxonParam);
    if (cached && (Date.now() - cached.ts) < INAT_CACHE_TTL_MS) {
      renderInatMarkers(cached.results);
      return;
    }

    const ctrl = typeof AbortController === 'function' ? new AbortController() : null;
    inatMapAbort = ctrl;

    inatLayerGroup.clearLayers();

    const inatStatusText = document.getElementById('txt-inat-status');
    if (inatStatusText) {
      inatStatusText.textContent = 'iNat: …';
    }

    const inatUrl =
      `https://api.inaturalist.org/v2/observations?place_id=7122&` +
      `taxon_id=${encodeURIComponent(taxonParam)}&quality_grade=research&photos=true&per_page=45&order_by=observed_on&` +
      `fields=(geojson:!t,observed_on:!t,place_guess:!t,uri:!t,photos:(url:!t),taxon:(name:!t,preferred_common_name:!t),user:(login:!t))`;

    fetch(inatUrl, ctrl ? { signal: ctrl.signal } : undefined)
      .then(res => res.json())
      .then(data => {
        if (reqId !== inatMapReqId || !state.inatLiveEnabled || state.mapMode === 'minerals') return;
        if (!data || !data.results) return;

        inatMapCache.set(taxonParam, { ts: Date.now(), results: data.results });
        renderInatMarkers(data.results);
      })
      .catch(err => {
        if (err && err.name === 'AbortError') return;
        if (reqId !== inatMapReqId) return;
        console.warn('Failed to load iNaturalist live stream:', err);
        inatLastCount = 'error';
        updateInatStatusLabel();
      });
  }

  // =========================================================================
  // Sidebar Lists: Locations, Species & Stats
  // =========================================================================
  function renderLocationsList(locations) {
    const container = document.getElementById('list-locations');
    const countBadge = document.getElementById('count-locations');

    if (countBadge) countBadge.textContent = locations.length;
    if (!container) return;

    if (state.activeTab !== 'locations') {
      sidebarTabDirty.locations = true;
      return;
    }
    sidebarTabDirty.locations = false;

    if (locations.length === 0) {
      container.innerHTML = `
        <div class="list-placeholder">
          <p>${UI_STRINGS[state.lang].noResults}</p>
        </div>
      `;
      return;
    }

    container.innerHTML = locations.map(loc => {
      const status = computeLocationStatus(loc, state.month, state.decade);
      const title = loc.names[state.lang] || loc.names.pt;
      const walkScore = loc.autumnWalkRating ? `⭐ ${loc.autumnWalkRating}/5` : '';
      const locateTitle = UI_STRINGS[state.lang].ariaLocatePlace;

      let foliageClass = '';
      if (status.foliage && (status.foliage.status === 'yellowing' || status.foliage.status === 'peak_yellow')) {
        foliageClass = 'badge-yellowing';
      }

      return `
        <div class="location-item-card" data-loc-card="${escapeHtml(loc.id)}">
          <button type="button" class="location-card-main" data-loc-id="${escapeHtml(loc.id)}">
            <div class="location-header-row">
              <div>
                <div class="location-name">${escapeHtml(title)}</div>
                <div class="location-region">${escapeHtml(loc.region)} • ${loc.elevationM}m</div>
              </div>
              ${walkScore ? `<span class="tag-badge badge-yellowing" title="${escapeHtml(UI_STRINGS[state.lang].walkScore)}">${walkScore}</span>` : ''}
            </div>
            <div class="location-tags-row">
              <span class="tag-badge ${foliageClass}">${foliageIcon(status.foliage.status)}${escapeHtml(status.foliage.label[state.lang])}</span>
              ${status.isFlowering ? `<span class="tag-badge badge-flowering">🌸 ${t3('Цветёт', 'Floração', 'Blooming')}</span>` : ''}
              ${status.isFruiting ? `<span class="tag-badge badge-fruiting">🌰 ${t3('Плодоносит', 'Frutificação', 'Fruiting')}</span>` : ''}
            </div>
          </button>
          <button type="button" class="btn-card-locate" data-locate-id="${escapeHtml(loc.id)}" title="${escapeHtml(locateTitle)}" aria-label="${escapeHtml(locateTitle)}: ${escapeHtml(title)}">
            <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M21 10c0 7-9 13-9 13s-9-6-9-13a9 9 0 0 1 18 0z"></path><circle cx="12" cy="10" r="3"></circle></svg>
          </button>
        </div>
      `;
    }).join('');
  }

  function renderSpeciesList(speciesList) {
    const container = document.getElementById('list-species');
    const countBadge = document.getElementById('count-species');

    if (countBadge) countBadge.textContent = speciesList.length;
    if (!container) return;

    if (state.activeTab !== 'species') {
      sidebarTabDirty.species = true;
      return;
    }
    sidebarTabDirty.species = false;

    if (speciesList.length === 0) {
      container.innerHTML = `
        <div class="list-placeholder">
          <p>${UI_STRINGS[state.lang].noResults}</p>
        </div>
      `;
      return;
    }

    const decadeNum = state.decade === 'early' ? 1 : state.decade === 'mid' ? 2 : 3;
    const periodKey = `${state.month}.${decadeNum}`;

    container.innerHTML = speciesList.map(sp => {
      const isFlowering = sp.phenology.floweringMonths.indexOf(state.month) !== -1;
      const isFruiting = sp.phenology.fruitingMonths.indexOf(state.month) !== -1;
      const commonName = sp.names[state.lang] || sp.names.pt;

      let foliageStatus = null;
      if (sp.leafType === 'deciduous') {
        foliageStatus = DATA.getNationalAutumnStatus(sp, periodKey);
      }

      const leafLabel = sp.leafType === 'evergreen'
        ? t3('Вечнозелёный', 'Perene', 'Evergreen')
        : t3('Листопадный', 'Caducifólio', 'Deciduous');

      return `
        <button type="button" class="species-item-card" data-sp-id="${escapeHtml(sp.id)}">
          <div class="species-card-top">
            <div>
              <div class="species-common-name">${sp.icon || '🌳'} ${escapeHtml(commonName)}</div>
              <div class="species-latin-name">${escapeHtml(sp.scientificName)}</div>
            </div>
            ${sp.sharePct ? `<span class="mono-badge">${sp.sharePct}% IFN6</span>` : ''}
          </div>
          <div class="location-tags-row">
            ${foliageStatus && foliageStatus.status !== 'green'
              ? `<span class="tag-badge ${foliageStatus.status === 'yellowing' || foliageStatus.status === 'peak_yellow' ? 'badge-yellowing' : ''}">${foliageIcon(foliageStatus.status)}${escapeHtml(foliageStatus.label[state.lang])}</span>`
              : `<span class="tag-badge">🌿 ${leafLabel}</span>`}
            ${isFlowering ? `<span class="tag-badge badge-flowering">🌸 ${t3('Цветёт', 'Floração', 'Blooming')}</span>` : ''}
            ${isFruiting ? `<span class="tag-badge badge-fruiting">🌰 ${t3('Плоды', 'Fruto', 'Fruiting')}</span>` : ''}
          </div>
        </button>
      `;
    }).join('');
  }

  function resolveStatSpeciesName(id) {
    const sp = DATA.getSpeciesById(id);
    if (sp) return sp.names[state.lang] || sp.names.pt;
    const grp = IFN6_GROUP_NAMES[id];
    if (grp) return grp[state.lang] || grp.pt;
    return id;
  }

  function renderStatsPanel() {
    const container = document.getElementById('stats-content');
    if (!container) return;

    if (state.activeTab !== 'stats') {
      sidebarTabDirty.stats = true;
      return;
    }
    sidebarTabDirty.stats = false;

    const stats = DATA.regionalStats;
    const s = UI_STRINGS[state.lang];
    const totals = stats.speciesNationalTotals || [];
    const maxPct = Math.max(...totals.map(d => d.sharePct || 0), 1);
    const barColors = {
      eucalyptus_globulus: '#0284c7',
      quercus_suber: '#15803d',
      pinus_pinaster: '#0f766e',
      quercus_rotundifolia: '#40916c',
      pinus_pinea: '#0d9488',
      quercus_deciduous: '#b45309',
      castanea_sativa: '#d97706',
      other_broadleaves: '#65a30d',
      other_conifers: '#047857',
      open_woodland_riparian: '#64748b'
    };

    const byId = {};
    totals.forEach(d => { byId[d.id] = d; });
    const kHa = id => (byId[id] ? `${Math.round(byId[id].areaHa / 1000)}k ha` : '—');
    const spPct = id => (byId[id] ? `${byId[id].sharePct}%` : '');

    container.innerHTML = `
      <div class="stats-card">
        <div class="stats-card-header">
          <span class="stats-card-title">${s.statNationalTitle}</span>
          <span class="stats-badge">ICNF ${stats.inventoryYear}</span>
        </div>
        <p class="stats-card-desc">${s.statNationalDesc}</p>
        <div class="stats-metrics-grid">
          <div class="stat-metric-box">
            <span class="metric-val">${stats.nationalForestCoveragePct}%</span>
            <span class="metric-lbl">${s.statLblCover}</span>
          </div>
          <div class="stat-metric-box">
            <span class="metric-val">${kHa('eucalyptus_globulus')}</span>
            <span class="metric-lbl">${escapeHtml(resolveStatSpeciesName('eucalyptus_globulus'))} (${spPct('eucalyptus_globulus')})</span>
          </div>
          <div class="stat-metric-box">
            <span class="metric-val">${kHa('quercus_suber')}</span>
            <span class="metric-lbl">${escapeHtml(resolveStatSpeciesName('quercus_suber'))} (${spPct('quercus_suber')})</span>
          </div>
          <div class="stat-metric-box">
            <span class="metric-val">${kHa('pinus_pinaster')}</span>
            <span class="metric-lbl">${escapeHtml(resolveStatSpeciesName('pinus_pinaster'))} (${spPct('pinus_pinaster')})</span>
          </div>
        </div>
      </div>

      <div class="stats-card" style="margin-top: 10px;">
        <div class="stats-card-header">
          <span class="stats-card-title">${s.statSpeciesChartTitle}</span>
        </div>
        <div class="stats-bar-list">
          ${totals.map(d => {
            const spObj = DATA.getSpeciesById(d.id);
            const name = resolveStatSpeciesName(d.id);
            const pctWidth = Math.max(2, (d.sharePct / maxPct) * 100);
            const fill = barColors[d.id] || '#52b788';
            const inner = `
              <div class="stats-bar-head">
                <span class="stats-bar-name">${escapeHtml(name)}</span>
                <span class="stats-bar-val mono">${d.sharePct}% · ${Math.round(d.areaHa / 1000)}k ha</span>
              </div>
              <div class="stats-bar-track">
                <div class="stats-bar-fill" style="width:${pctWidth.toFixed(1)}%; background:${fill};"></div>
              </div>`;
            return spObj
              ? `<button type="button" class="stats-bar-row stats-bar-clickable" data-stat-sp="${escapeHtml(d.id)}" title="${escapeHtml(s.btnFilterSpeciesMap)}">${inner}</button>`
              : `<div class="stats-bar-row">${inner}</div>`;
          }).join('')}
        </div>
      </div>

      <div class="stats-card" style="margin-top: 10px;">
        <div class="stats-card-header">
          <span class="stats-card-title">${s.statRegionalTitle}</span>
        </div>
        <div class="pills-grid" style="margin-top: 8px;">
          ${stats.nutsII.map(r => `
            <div style="background: var(--bg-dark-inset); padding: 8px; border-radius: 6px; border: 1px solid var(--border-subtle);">
              <div style="display: flex; justify-content: space-between; font-weight: 600; font-size: 0.82rem; color: #f4ede4;">
                <span>${escapeHtml(r.names[state.lang] || r.names.pt)}</span>
                <span class="mono" style="color: #74c69d;">${r.forestCoveragePct}%</span>
              </div>
              <div style="font-size: 0.72rem; color: #9eb5aa; margin-top: 2px;">
                ${(r.totalForestHa / 1000).toFixed(0)}k ha • ${r.dominantSpecies.slice(0, 3).map(d => {
                  return escapeHtml(resolveStatSpeciesName(d.id)) + ' (' + d.sharePct + '%)';
                }).join(', ')}
              </div>
            </div>
          `).join('')}
        </div>
      </div>
    `;
  }

  // =========================================================================
  // Quick Species Pills & Specific Species Filtering
  // =========================================================================
  function renderQuickSpeciesPills() {
    const container = document.getElementById('quick-species-pills');
    if (!container) return;

    const featuredIds = [
      'castanea_sativa', 'arbutus_unedo', 'quercus_suber', 'quercus_rotundifolia',
      'quercus_robur', 'fagus_sylvatica', 'pinus_pinaster', 'pinus_pinea',
      'eucalyptus_globulus', 'ceratonia_siliqua', 'crataegus_monogyna', 'prunus_dulcis'
    ];

    container.innerHTML = `
      <button class="species-pill-chip ${state.specificSpecies === 'all' ? 'active' : ''}" onclick="window.florestasApp.filterBySpecies('all')">
        🌐 ${UI_STRINGS[state.lang].forestAll}
      </button>
      ${featuredIds.map(id => {
        const sp = DATA.getSpeciesById(id);
        if (!sp) return '';
        const name = sp.names[state.lang] || sp.names.pt;
        return `
          <button class="species-pill-chip ${state.specificSpecies === sp.id ? 'active' : ''}" onclick="window.florestasApp.filterBySpecies('${sp.id}')">
            <span>${sp.icon || '🌲'}</span>
            <span>${name.split('(')[0].trim()}</span>
          </button>
        `;
      }).join('')}
    `;
  }

  function activePresetKey() {
    const same = (set, arr) => set.size === arr.length && arr.every(x => set.has(x));
    if (state.specificSpecies !== 'all') return null;
    return Object.keys(FILTER_PRESETS).find(k => same(state.forestTypes, FILTER_PRESETS[k].types) && same(state.phenoStates, FILTER_PRESETS[k].phenos)) || null;
  }

  function updateFilterBadges() {
    const forestCount = state.specificSpecies !== 'all' ? 1 : (state.forestTypes.size + state.phenoStates.size);
    const fBadge = document.getElementById('badge-active-filters');
    if (fBadge) {
      fBadge.textContent = String(forestCount);
      fBadge.classList.toggle('hidden', forestCount === 0);
    }
    const sideReset = document.getElementById('btn-sidebar-reset-filters');
    if (sideReset) sideReset.classList.toggle('hidden', forestCount === 0);

    const spBadge = document.getElementById('badge-selected-species');
    const spDetails = document.getElementById('details-specific-species');
    if (spBadge) {
      if (state.specificSpecies !== 'all') {
        const sp = DATA.getSpeciesById(state.specificSpecies);
        spBadge.textContent = sp ? (sp.names[state.lang] || sp.names.pt).split('(')[0].trim() : '';
        spBadge.classList.remove('hidden');
        if (spDetails) spDetails.open = true;
      } else {
        spBadge.textContent = '';
        spBadge.classList.add('hidden');
      }
    }

    const layerTag = document.getElementById('tag-layers-summary');
    if (layerTag) {
      const parts = [];
      if (state.wmsEnabled) parts.push(`COS ${Math.round(state.wmsOpacity * 100)}%`);
      else parts.push(t3('COS выкл.', 'COS off', 'COS off'));
      if (state.cpvEnabled) parts.push('CPV');
      if (state.inatLiveEnabled) parts.push('iNat');
      layerTag.textContent = parts.join(' · ');
    }

    const m = state.minerals;
    const minCount =
      Object.values(m.layers).filter(v => !v).length +
      (m.areaGroups !== null ? 1 : 0) +
      (m.group !== 'all' ? 1 : 0) +
      (m.substance !== 'all' ? 1 : 0);
    const mBadge = document.getElementById('badge-min-filters');
    if (mBadge) {
      mBadge.textContent = String(minCount);
      mBadge.classList.toggle('hidden', minCount === 0);
    }
  }

  function syncFilterButtons(flash) {
    document.querySelectorAll('#filter-forest-type .forest-filter-btn').forEach(b => {
      const t = b.getAttribute('data-type');
      const on = t === 'all' ? state.forestTypes.size === 0 : state.forestTypes.has(t);
      b.classList.toggle('active', on);
      b.setAttribute('aria-pressed', on ? 'true' : 'false');
      if (flash && on && t !== 'all') { b.classList.remove('chip-flash'); void b.offsetWidth; b.classList.add('chip-flash'); }
    });
    document.querySelectorAll('#filter-phenology .pheno-filter-btn').forEach(b => {
      const p = b.getAttribute('data-pheno');
      const on = p === 'all' ? state.phenoStates.size === 0 : state.phenoStates.has(p);
      b.classList.toggle('active', on);
      b.setAttribute('aria-pressed', on ? 'true' : 'false');
      if (flash && on && p !== 'all') { b.classList.remove('chip-flash'); void b.offsetWidth; b.classList.add('chip-flash'); }
    });
    const preset = activePresetKey();
    document.querySelectorAll('.mode-tab').forEach(t => {
      const on = t.getAttribute('data-mode') === preset;
      t.classList.toggle('active', on);
      t.setAttribute('aria-selected', on ? 'true' : 'false');
    });
    updateFilterBadges();
  }

  function applyFilters(opts) {
    syncFilterButtons(opts && opts.flash);
    updateWmsLayer();
    renderActivePhenomenonCard();
    renderQuickSpeciesPills();
    renderLocationMarkers();
    renderSpeciesList(getFilteredSpecies());
  }

  function chipLabel(selector) {
    const el = document.querySelector(selector + ' .pill-name');
    // Drop explanatory parentheses: 'жёлтые листья (пик для прогулок)' → 'жёлтые листья'
    return el ? el.textContent.replace(/\s*\([^)]*\)/g, '').trim().toLowerCase() : '';
  }

  // One-line "what is on the map" summary under the filter cards
  function updateFilterSummary() {
    const el = document.getElementById('filter-summary');
    if (!el) return;
    const fs = FILTER_STRINGS[state.lang] || FILTER_STRINGS.pt;
    const parts = [];
    if (state.specificSpecies !== 'all') {
      const sp = DATA.getSpeciesById(state.specificSpecies);
      if (sp) parts.push(sp.names[state.lang] || sp.names.pt);
    } else {
      if (state.forestTypes.size) parts.push(Array.from(state.forestTypes).map(t => chipLabel(`#filter-forest-type [data-type="${t}"]`)).join(' / '));
      if (state.phenoStates.size) parts.push(Array.from(state.phenoStates).map(p => chipLabel(`#filter-phenology [data-pheno="${p}"]`)).join(' / '));
    }
    const codes = state.specificSpecies !== 'all' ? null : getActiveCodeSet();
    const codesTxt = codes === null ? (state.specificSpecies !== 'all' ? fs.codes((DATA.getSpeciesById(state.specificSpecies) || {}).dgtCosCodes ? DATA.getSpeciesById(state.specificSpecies).dgtCosCodes.length : 0) : fs.codesAll)
      : codes.length ? fs.codes(codes.length) : fs.none;
    el.textContent = fs.summary(parts.length ? parts.join(' × ') : fs.allForests, codesTxt, getFilteredLocations().length);
    el.classList.toggle('summary-empty', codes !== null && codes.length === 0);
  }

  function updatePresetHints() {
    const fs = FILTER_STRINGS[state.lang] || FILTER_STRINGS.pt;
    [['txt-mode-all-sub', fs.presetAll], ['txt-mode-autumn-sub', fs.presetAutumn], ['txt-mode-blooming-sub', fs.presetBlooming], ['txt-filter-hint', fs.hint]]
      .forEach(([id, txt]) => { const e = document.getElementById(id); if (e) e.textContent = txt; });
    const pAll = document.getElementById('tab-mode-all');
    const pAut = document.getElementById('tab-mode-autumn');
    const pBlm = document.getElementById('tab-mode-blooming');
    if (pAll) pAll.title = fs.presetAll;
    if (pAut) pAut.title = fs.presetAutumn;
    if (pBlm) pBlm.title = fs.presetBlooming;
  }

  function filterBySpecies(spId) {
    state.specificSpecies = spId;

    // A single species overrides the chip filters
    if (spId !== 'all') {
      state.forestTypes = new Set();
      state.phenoStates = new Set();
    }
    syncFilterButtons();

    // Update select dropdown value
    const sel = document.getElementById('select-specific-species');
    if (sel) sel.value = spId;

    // Sychronize WMS polygon CQL immediately
    updateWmsLayer();

    // Re-render markers, active phenomena and sidebar
    renderLocationMarkers();
    renderSpeciesList(getFilteredSpecies());
    renderQuickSpeciesPills();
    renderActivePhenomenonCard();

    if (state.inatLiveEnabled && state.mapMode === 'forests') {
      loadInatObservations();
    }
  }

  function resetAllFilters() {
    if (state.mapMode === 'minerals') {
      state.minerals.layers = { minerals: true, cave: true, cave_mce: true, mine: true, mine_abandoned: true };
      state.minerals.areaGroups = null;
      state.minerals.group = 'all';
      state.minerals.substance = 'all';
      state.minerals.query = '';
      const searchEl = document.getElementById('input-min-search');
      const clearMinBtn = document.getElementById('btn-clear-min-search');
      if (searchEl) searchEl.value = '';
      if (clearMinBtn) clearMinBtn.classList.add('hidden');
      if (!mineralsDataLoaded) return;
      renderMineralsPanel({ skipList: true });
      renderAreasLayer();
      refreshMinerals();
      return;
    }

    state.forestTypes = new Set();
    state.phenoStates = new Set();
    state.specificSpecies = 'all';
    syncFilterButtons();

    const sel = document.getElementById('select-specific-species');
    if (sel) sel.value = 'all';

    updateWmsLayer();
    renderLocationMarkers();
    renderSpeciesList(getFilteredSpecies());
    renderQuickSpeciesPills();
    renderActivePhenomenonCard();

    if (state.inatLiveEnabled && state.mapMode === 'forests') {
      loadInatObservations();
    }
  }

  // =========================================================================
  // Modals Management
  // =========================================================================
  function formatDetailPeriodHeading() {
    const monthName = MONTH_NAMES[state.lang][state.month - 1].split('•')[1].trim();
    const range = state.decade === 'early' ? '1–10' : state.decade === 'mid' ? '11–20' : '21–31';
    return t3(`Состояние: ${monthName} (${range})`, `Estado: ${monthName} (${range})`, `Status: ${monthName} (${range})`);
  }

  function foliageIcon(statusKey) {
    if (statusKey === 'evergreen') return '🌿 ';
    if (statusKey === 'unknown') return '❔ ';
    if (statusKey === 'falling') return '🍁 ';
    if (statusKey === 'fallen') return '🪵 ';
    return '🍂 ';
  }

  function renderLocationSourcesSection(loc) {
    const sec = document.getElementById('detail-section-sources');
    const content = document.getElementById('detail-sources-content');
    const summary = document.getElementById('txt-detail-sources-summary');
    if (!sec || !content) return;

    const hasSources = Array.isArray(loc && loc.sources) && loc.sources.length > 0;
    const hasNotes = !!(loc && loc.sourceNotes);
    if (!hasSources && !hasNotes) {
      sec.classList.add('hidden');
      content.innerHTML = '';
      return;
    }

    if (summary) summary.textContent = UI_STRINGS[state.lang].detailSourcesSummary;
    let html = '';
    if (hasSources) {
      html += '<ul class="detail-sources-list">' + loc.sources.map(src => {
        const str = String(src || '');
        const urlMatch = str.match(/^(https?:\/\/[^\s)]+)(.*)$/i);
        if (urlMatch && safeHttpUrl(urlMatch[1])) {
          const url = urlMatch[1];
          const extra = urlMatch[2] || '';
          return `<li><a href="${escapeHtml(url)}" target="_blank" rel="noopener">${escapeHtml(url)}</a>${escapeHtml(extra)}</li>`;
        }
        return `<li>${escapeHtml(str)}</li>`;
      }).join('') + '</ul>';
    }
    if (hasNotes) {
      html += `<p class="detail-source-notes">${escapeHtml(loc.sourceNotes)}</p>`;
    }
    content.innerHTML = html;
    sec.classList.remove('hidden');
  }

  function openLocationModal(locId, opts) {
    const loc = DATA.getLocationById(locId);
    if (!loc) return;

    state.selectedLocation = loc;
    state.selectedSpecies = null;
    const status = computeLocationStatus(loc, state.month, state.decade);

    const modal = document.getElementById('modal-detail');
    if (!modal) return;
    const s = UI_STRINGS[state.lang];

    document.getElementById('detail-title').textContent = loc.names[state.lang] || loc.names.pt;
    const subtitleParts = [
      loc.region,
      `${s.elevation}: ${loc.elevationM}m`
    ];
    if (loc.autumnWalkRating) subtitleParts.push(`⭐ ${loc.autumnWalkRating}/5`);
    document.getElementById('detail-subtitle').textContent = subtitleParts.join(' • ');
    document.getElementById('detail-description').textContent = loc.summary[state.lang] || loc.summary.pt;

    const catObj = CATEGORY_LABELS[loc.dominantCategory];
    document.getElementById('detail-category').textContent = catObj ? (catObj[state.lang] || catObj.pt) : loc.dominantCategory;
    document.getElementById('detail-foliage-status').textContent =
      `${foliageIcon(status.foliage.status)}${status.foliage.label[state.lang]}`;

    const nowHeading = document.getElementById('txt-detail-now-heading');
    if (nowHeading) nowHeading.textContent = formatDetailPeriodHeading();

    const trailsHeading = document.getElementById('txt-detail-trails-heading');
    if (trailsHeading) trailsHeading.textContent = s.detailTrailsHeading;

    const locateBtnTxt = document.getElementById('txt-btn-locate-map');
    if (locateBtnTxt) locateBtnTxt.textContent = s.btnLocateMap;

    const gmapsBtn = document.getElementById('btn-detail-gmaps');
    const gmapsTxt = document.getElementById('txt-btn-detail-gmaps');
    if (gmapsBtn) {
      gmapsBtn.href = googleMapsUrl(loc.lat, loc.lng);
      gmapsBtn.classList.remove('hidden');
    }
    if (gmapsTxt) gmapsTxt.textContent = googleMapsLabel();

    document.getElementById('detail-box-foliage').textContent = status.foliage.label[state.lang];
    document.getElementById('detail-box-flowering').textContent =
      status.isFlowering
        ? status.floweringSpecies.map(sp => sp.names[state.lang] || sp.names.pt).join(', ')
        : t3('Нет активного цветения', 'Sem floração nesta época', 'Nothing flowering now');
    document.getElementById('detail-box-fruiting').textContent =
      status.isFruiting
        ? status.fruitingSpecies.map(sp => sp.names[state.lang] || sp.names.pt).join(', ')
        : t3('Период покоя семян', 'Sem maturação nesta época', 'No ripe fruit now');

    renderPhenologyCalendar(loc, null);

    const trailsContainer = document.getElementById('detail-trails-list');
    if (trailsContainer) {
      const trailName = loc.trails[state.lang] || loc.trails.pt;
      // Places without an officially marked trail say so instead of showing an empty card
      trailsContainer.innerHTML = !trailName
        ? `<p class="trail-meta">${t3(
            'Официальная маркированная тропа не найдена в источниках.',
            'Sem percurso pedestre homologado identificado nas fontes.',
            'No officially marked trail found in the sources.'
          )}</p>`
        : `
        <div class="trail-item">
          <div class="trail-info">
            <span class="trail-title">🥾 ${escapeHtml(trailName)}</span>
            <span class="trail-meta">${s.routePR} • ${loc.elevationM}m • ${escapeHtml(loc.region)}</span>
          </div>
          ${loc.autumnWalkRating ? `<span class="trail-badge-autumn">⭐ ${loc.autumnWalkRating}/5</span>` : ''}
        </div>
      `;
    }

    renderLocationSourcesSection(loc);

    if (!opts || !opts.skipInat) {
      loadLocalInatPhotos(loc.lat, loc.lng, loc.speciesIds);
    }

    modal.classList.remove('hidden');
  }

  function openSpeciesModal(spId, opts) {
    const sp = DATA.getSpeciesById(spId);
    if (!sp) return;

    state.selectedSpecies = sp;
    state.selectedLocation = null;
    const decadeNum = state.decade === 'early' ? 1 : state.decade === 'mid' ? 2 : 3;
    const periodKey = `${state.month}.${decadeNum}`;

    const modal = document.getElementById('modal-detail');
    if (!modal) return;
    const s = UI_STRINGS[state.lang];

    const commonName = sp.names[state.lang] || sp.names.pt;
    document.getElementById('detail-title').textContent = `${sp.icon || '🌳'} ${commonName}`;
    document.getElementById('detail-subtitle').textContent =
      `${sp.scientificName} • ${sp.sharePct ? 'IFN6: ' + sp.areaHa.toLocaleString() + ' ha (' + sp.sharePct + '%)' : 'Flora de Portugal'}`;
    document.getElementById('detail-description').textContent =
      (sp.descriptions[state.lang] || sp.descriptions.pt) +
      '\n\n' +
      (sp.phenology.phenologyNotes[state.lang] || sp.phenology.phenologyNotes.pt);

    let folStatus = { status: 'evergreen', label: { ru: 'Вечнозеленый', pt: 'Perenifólio', en: 'Evergreen' } };
    if (sp.leafType === 'deciduous') {
      folStatus = DATA.getNationalAutumnStatus(sp, periodKey);
    }

    document.getElementById('detail-category').textContent = sp.scientificName;
    document.getElementById('detail-foliage-status').textContent =
      `${foliageIcon(folStatus.status)}${folStatus.label[state.lang]}`;

    const nowHeading = document.getElementById('txt-detail-now-heading');
    if (nowHeading) nowHeading.textContent = formatDetailPeriodHeading();

    const trailsHeading = document.getElementById('txt-detail-trails-heading');
    if (trailsHeading) trailsHeading.textContent = s.detailSpeciesLocationsHeading;

    const locateBtnTxt = document.getElementById('txt-btn-locate-map');
    if (locateBtnTxt) locateBtnTxt.textContent = s.btnFilterSpeciesMap;

    const gmapsBtn = document.getElementById('btn-detail-gmaps');
    if (gmapsBtn) gmapsBtn.classList.add('hidden');

    renderLocationSourcesSection(null);

    document.getElementById('detail-box-foliage').textContent = folStatus.label[state.lang];
    document.getElementById('detail-box-flowering').textContent =
      sp.phenology.floweringMonths.indexOf(state.month) !== -1
        ? t3('В полном цвету', 'Floração ativa', 'In bloom')
        : t3('Цветение не наблюдается', 'Sem floração', 'Not flowering');
    document.getElementById('detail-box-fruiting').textContent =
      sp.phenology.fruitingMonths.indexOf(state.month) !== -1
        ? t3('Созревание плодов / семян', 'Maturação de fruto', 'Fruit / seed ripening')
        : t3('Вне периода сбора', 'Fora da época', 'Out of season');

    renderPhenologyCalendar(null, sp);

    const trailsContainer = document.getElementById('detail-trails-list');
    if (trailsContainer) {
      const bestLocations = DATA.locations.filter(l => (l.speciesIds || []).indexOf(sp.id) !== -1);
      const viewTxt = t3('Открыть', 'Ver', 'View');
      const wideTxt = t3('Широко распространён по всей Португалии.', 'Distribuição ampla em Portugal.', 'Widely distributed across Portugal.');
      trailsContainer.innerHTML = bestLocations.map(l => `
        <button type="button" class="trail-item trail-item-btn" data-open-loc="${escapeHtml(l.id)}">
          <div class="trail-info">
            <span class="trail-title">🌲 ${escapeHtml(l.names[state.lang] || l.names.pt)}</span>
            <span class="trail-meta">${escapeHtml(l.region)} • ${l.elevationM}m</span>
          </div>
          <span class="btn-sm btn-outline-forest">${viewTxt}</span>
        </button>
      `).join('') || `<p class="trail-meta">${wideTxt}</p>`;
      trailsContainer.querySelectorAll('[data-open-loc]').forEach(btn => {
        btn.addEventListener('click', () => openLocationModal(btn.getAttribute('data-open-loc')));
      });
    }

    if (!opts || !opts.skipInat) {
      loadSpeciesInatPhotos(sp.inatTaxonId);
    }

    modal.classList.remove('hidden');
  }

  function renderPhenologyCalendar(loc, sp) {
    const container = document.getElementById('detail-phenology-calendar');
    if (!container) return;

    const monthsShort = MONTHS_SHORT[state.lang] || MONTHS_SHORT.pt;
    const currentMonth = state.month;
    const ttlFol = t3('Листва', 'Folhagem', 'Foliage');
    const ttlFl = t3('Цветение', 'Floração', 'Flowering');
    const ttlFr = t3('Плодоношение', 'Frutificação', 'Fruiting');
    const clickHint = t3('Нажмите, чтобы перейти к этому месяцу', 'Clique para mudar para este mês', 'Click to jump to this month');

    let calendarHtml = '<div class="pheno-grid">';

    for (let m = 1; m <= 12; m++) {
      let isFl = false;
      let isFr = false;
      let folSymbol = '🌿';

      if (sp) {
        isFl = sp.phenology.floweringMonths.indexOf(m) !== -1;
        isFr = sp.phenology.fruitingMonths.indexOf(m) !== -1;
        if (sp.leafType === 'deciduous') {
          const st = DATA.getNationalAutumnStatus(sp, `${m}.2`);
          if (st.status === 'yellowing' || st.status === 'peak_yellow') folSymbol = '🍂';
          else if (st.status === 'falling') folSymbol = '🍁';
          else if (st.status === 'fallen') folSymbol = '🪵';
        }
      } else if (loc) {
        const st = computeLocationStatus(loc, m, 'mid');
        isFl = st.isFlowering;
        isFr = st.isFruiting;
        if (st.foliage) {
          if (st.foliage.status === 'unknown') folSymbol = '❔';
          else if (st.foliage.status === 'yellowing' || st.foliage.status === 'peak_yellow') folSymbol = '🍂';
          else if (st.foliage.status === 'falling') folSymbol = '🍁';
          else if (st.foliage.status === 'fallen') folSymbol = '🪵';
        }
      }

      calendarHtml += `
        <button type="button" class="pheno-month-col ${m === currentMonth ? 'current-month' : ''}" data-month="${m}" title="${escapeHtml(clickHint)}">
          <span class="pheno-month-header">${monthsShort[m - 1]}</span>
          <span class="pheno-cell" title="${ttlFol}">${folSymbol}</span>
          <span class="pheno-cell" title="${ttlFl}">${isFl ? '🌸' : '—'}</span>
          <span class="pheno-cell" title="${ttlFr}">${isFr ? '🌰' : '—'}</span>
        </button>
      `;
    }

    calendarHtml += '</div>';
    container.innerHTML = calendarHtml;
  }

  function loadLocalInatPhotos(lat, lng, speciesIds) {
    const container = document.getElementById('detail-inat-photos');
    if (!container) return;

    if (inatModalAbort) { inatModalAbort.abort(); inatModalAbort = null; }
    const reqId = ++inatModalReqId;
    const ctrl = typeof AbortController === 'function' ? new AbortController() : null;
    inatModalAbort = ctrl;

    container.innerHTML = `
      <div class="inat-loading-placeholder">
        <span class="spinner-sm"></span>
        <span>${escapeHtml(UI_STRINGS[state.lang].inatLoading)}</span>
      </div>
    `;

    const url = `https://api.inaturalist.org/v2/observations?lat=${lat}&lng=${lng}&radius=25&quality_grade=research&photos=true&per_page=6&order_by=observed_on&fields=(uri:!t,photos:(url:!t),taxon:(name:!t,preferred_common_name:!t))`;

    fetch(url, ctrl ? { signal: ctrl.signal } : undefined)
      .then(res => res.json())
      .then(data => {
        if (reqId !== inatModalReqId) return;
        if (!data || !data.results || data.results.length === 0) {
          container.innerHTML = `<p class="trail-meta">${t3(
            'Нет свежих фотонаблюдений поблизости.',
            'Sem fotografias recentes nas imediações.',
            'No recent photo observations nearby.'
          )}</p>`;
          return;
        }

        container.innerHTML = data.results.map(obs => {
          const rawPhoto = obs.photos && obs.photos[0] ? obs.photos[0].url.replace('square', 'medium') : '';
          const photo = safeHttpUrl(rawPhoto);
          const uri = safeHttpUrl(obs.uri) || 'https://www.inaturalist.org/';
          const name = obs.taxon ? (obs.taxon.preferred_common_name || obs.taxon.name) : 'Planta';
          return `
            <a href="${escapeHtml(uri)}" target="_blank" rel="noopener" class="inat-photo-card" title="${escapeHtml(name)}">
              ${photo ? `<img src="${escapeHtml(photo)}" loading="lazy" decoding="async" alt="${escapeHtml(name)}">` : ''}
              <div class="inat-photo-caption">${escapeHtml(name)}</div>
            </a>
          `;
        }).join('');
      })
      .catch(err => {
        if (err && err.name === 'AbortError') return;
        if (reqId !== inatModalReqId) return;
        container.innerHTML = `<p class="trail-meta">${t3(
          'iNaturalist недоступен или нет соединения.',
          'iNaturalist offline ou sem ligação.',
          'iNaturalist offline or unreachable.'
        )}</p>`;
      });
  }

  function loadSpeciesInatPhotos(taxonId) {
    const container = document.getElementById('detail-inat-photos');
    if (!container || !taxonId) return;

    if (inatModalAbort) { inatModalAbort.abort(); inatModalAbort = null; }
    const reqId = ++inatModalReqId;
    const ctrl = typeof AbortController === 'function' ? new AbortController() : null;
    inatModalAbort = ctrl;

    container.innerHTML = `
      <div class="inat-loading-placeholder">
        <span class="spinner-sm"></span>
        <span>${escapeHtml(UI_STRINGS[state.lang].inatLoading)}</span>
      </div>
    `;

    const url = `https://api.inaturalist.org/v2/observations?place_id=7122&taxon_id=${encodeURIComponent(taxonId)}&quality_grade=research&photos=true&per_page=6&order_by=observed_on&fields=(uri:!t,place_guess:!t,photos:(url:!t))`;

    fetch(url, ctrl ? { signal: ctrl.signal } : undefined)
      .then(res => res.json())
      .then(data => {
        if (reqId !== inatModalReqId) return;
        if (!data || !data.results || data.results.length === 0) {
          container.innerHTML = `<p class="trail-meta">${t3(
            'Нет фотонаблюдений для этого вида.',
            'Sem observações fotográficas.',
            'No photo observations available.'
          )}</p>`;
          return;
        }

        container.innerHTML = data.results.map(obs => {
          const rawPhoto = obs.photos && obs.photos[0] ? obs.photos[0].url.replace('square', 'medium') : '';
          const photo = safeHttpUrl(rawPhoto);
          const uri = safeHttpUrl(obs.uri) || 'https://www.inaturalist.org/';
          const place = obs.place_guess || 'Portugal';
          return `
            <a href="${escapeHtml(uri)}" target="_blank" rel="noopener" class="inat-photo-card" title="${escapeHtml(place)}">
              ${photo ? `<img src="${escapeHtml(photo)}" loading="lazy" decoding="async" alt="iNaturalist">` : ''}
              <div class="inat-photo-caption">📍 ${escapeHtml(place)}</div>
            </a>
          `;
        }).join('');
      })
      .catch(err => {
        if (err && err.name === 'AbortError') return;
        if (reqId !== inatModalReqId) return;
        container.innerHTML = `<p class="trail-meta">${t3(
          'iNaturalist недоступен.',
          'iNaturalist offline.',
          'iNaturalist offline.'
        )}</p>`;
      });
  }

  // =========================================================================
  // Active Layer & Phenomenon Explainer Dynamic Banner
  // =========================================================================
  function updateActiveLayerExplainer() {
    const banner = document.getElementById('active-layer-explainer');
    const iconEl = document.getElementById('explainer-icon');
    const titleEl = document.getElementById('explainer-title');
    const badgeEl = document.getElementById('explainer-badge');
    const descEl = document.getElementById('explainer-desc');
    const resetBtn = document.getElementById('btn-reset-filters');

    if (!banner || !iconEl || !titleEl || !badgeEl || !descEl) return;
    if (state.mapMode === 'minerals') {
      updateMineralsExplainer();
      return;
    }

    banner.classList.remove('warning-mode');

    let icon = '🌲';
    let title = '';
    let badge = 'DGT COS 2025';
    let desc = '';
    let hasFilter = false;

    const lang = state.lang || 'ru';
    const decadeNum = state.decade === 'early' ? 1 : state.decade === 'mid' ? 2 : 3;
    const periodKey = `${state.month}.${decadeNum}`;
    // Single-chip selections keep their detailed texts; anything else is a combination
    const singlePheno = state.phenoStates.size === 1 && !state.forestTypes.size ? Array.from(state.phenoStates)[0] : 'all';
    const singleType = state.forestTypes.size === 1 && !state.phenoStates.size ? Array.from(state.forestTypes)[0] : 'all';
    const isCombo = (state.forestTypes.size || state.phenoStates.size) && singlePheno === 'all' && singleType === 'all';
    updateFilterSummary();

    if (state.specificSpecies !== 'all') {
      hasFilter = true;
      const sp = DATA.getSpeciesById(state.specificSpecies);
      if (sp) {
        icon = sp.icon || '🌲';
        const spName = sp.names[lang] || sp.names.pt;
        const codesStr = (sp.dgtCosCodes || []).join(', ');
        badge = `COS ${codesStr}`;
        const isProxy = !DATA.isCosMappable(sp);
        if (isProxy) banner.classList.add('warning-mode');
        if (lang === 'ru') {
          title = `Вид: ${spName}`;
          desc = isProxy
            ? `В DGT COS нет отдельного класса для этого вида. Показаны классы-местообитания, где он обычно встречается (коды: ${codesStr}) — сам вид присутствует не на каждом участке.`
            : `Отображаются только участки произрастания данного вида по DGT COS (коды: ${codesStr}).`;
        } else if (lang === 'pt') {
          title = `Espécie: ${spName}`;
          desc = isProxy
            ? `A COS da DGT não tem classe própria para esta espécie. Mostram-se as classes de habitat onde ocorre habitualmente (${codesStr}) — nem todos os polígonos a contêm.`
            : `Apresenta apenas os polígonos DGT COS específicos (${codesStr}) desta espécie.`;
        } else {
          title = `Species: ${spName}`;
          desc = isProxy
            ? `DGT COS has no class of its own for this species. Showing the habitat classes where it typically grows (${codesStr}) — not every polygon contains it.`
            : `Displaying only official DGT COS parcels (${codesStr}) for this tree species.`;
        }
      }
    } else if (isCombo) {
      hasFilter = true;
      const fs = FILTER_STRINGS[lang] || FILTER_STRINGS.pt;
      const codes = getActiveCodeSet() || [];
      const names = [];
      if (state.forestTypes.size) names.push(Array.from(state.forestTypes).map(t => chipLabel(`#filter-forest-type [data-type="${t}"]`)).join(' / '));
      if (state.phenoStates.size) names.push(Array.from(state.phenoStates).map(p => chipLabel(`#filter-phenology [data-pheno="${p}"]`)).join(' / '));
      icon = state.phenoStates.has('foliage_fallen') ? '🪵' : state.phenoStates.has('foliage_yellowing') ? '🍂' : state.phenoStates.has('flowering') ? '🌸' : '🔎';
      title = `${fs.comboTitle}: ${names.join(' × ')}`;
      badge = codes.length ? `COS ${codes.length}` : 'COS 0';
      if (codes.length) {
        const spNames = getSpeciesBehindCodes(codes).map(sp => sp.names[lang] || sp.names.pt).join(', ');
        const foliage = ['foliage_yellowing', 'foliage_fallen', 'foliage_green'].some(p => state.phenoStates.has(p));
        desc = fs.comboDesc(codes.join(', '), spNames) + (foliage ? fs.zone : '');
      } else {
        banner.classList.add('warning-mode');
        desc = fs.comboEmpty;
      }
    } else if (singlePheno !== 'all') {
      hasFilter = true;
      const ph = getMappedPhenoSpecies(singlePheno, periodKey);
      const names = list => list.map(s => s.names[lang] || s.names.pt).join(', ');
      const spNames = names(ph.mapped);
      const count = ph.all.length;
      // Species without their own COS class cannot be drawn as polygons; say so explicitly
      const unmappedNote = ph.unmapped.length === 0 ? '' : lang === 'ru'
        ? ` Без отдельного класса COS (только маркеры): ${names(ph.unmapped)}.`
        : lang === 'pt'
        ? ` Sem classe COS própria (apenas marcadores): ${names(ph.unmapped)}.`
        : ` No COS class of their own (markers only): ${names(ph.unmapped)}.`;
      const zoneNote = lang === 'ru'
        ? ' В слое COS нет высот: участок подсвечен, если фаза наступила хотя бы в одной высотной зоне — местные сроки смотрите на маркерах.'
        : lang === 'pt'
        ? ' A COS não inclui altitude: o polígono é destacado se a fase ocorre em pelo menos uma faixa altitudinal — veja os marcadores para datas locais.'
        : ' COS has no elevation data: a polygon is highlighted if the phase occurs in at least one altitude band — check markers for local timing.';
      const hiddenNote = lang === 'ru' ? ' Полигоны WMS скрыты.' : lang === 'pt' ? ' Polígonos WMS ocultados.' : ' WMS polygons are hidden.';
      if (ph.mapped.length === 0) banner.classList.add('warning-mode');

      if (singlePheno === 'foliage_yellowing') {
        icon = '🍂';
        badge = lang === 'ru' ? 'Золотая осень' : lang === 'pt' ? 'Pico Dourado' : 'Golden Peak';
        if (lang === 'ru') {
          title = `Золотая листва: ${count} вид(ов)`;
          desc = ph.mapped.length > 0
            ? `Подсвечены лиственные леса (${spNames}).${zoneNote}`
            : `В текущий период ни в одной высотной зоне нет картируемых видов с желтеющей листвой.${hiddenNote}`;
        } else if (lang === 'pt') {
          title = `Folhagem dourada: ${count} espécie(s)`;
          desc = ph.mapped.length > 0
            ? `Destacadas as folhosas caducifólias (${spNames}).${zoneNote}`
            : `Neste período nenhuma espécie cartografável está em amarelecimento foliar em qualquer faixa altitudinal.${hiddenNote}`;
        } else {
          title = `Golden foliage: ${count} species`;
          desc = ph.mapped.length > 0
            ? `Highlighting deciduous forests (${spNames}).${zoneNote}`
            : `No mappable species is yellowing in any altitude band during this period.${hiddenNote}`;
        }
        desc += unmappedNote;
      } else if (singlePheno === 'foliage_fallen') {
        icon = '🪵';
        badge = lang === 'ru' ? 'Зимний покой' : lang === 'pt' ? 'Folhas Caídas' : 'Fallen Leaves';
        if (ph.mapped.length === 0) {
          if (lang === 'ru') {
            title = `Опавшая листва: ${count} вид(ов)`;
            desc = `В выбранный период ни в одной высотной зоне листопад ещё не начался: дубравы и каштаны стоят в зелёном или золотом уборе.${hiddenNote}`;
          } else if (lang === 'pt') {
            title = `Folhas caídas: ${count} espécie(s)`;
            desc = `No período escolhido a queda da folha ainda não começou em nenhuma faixa altitudinal: soutos e carvalhais mantêm copa verde ou dourada.${hiddenNote}`;
          } else {
            title = `Fallen leaves: ${count} species`;
            desc = `In the selected period leaf fall has not started in any altitude band: canopies are still green or golden.${hiddenNote}`;
          }
        } else if (lang === 'ru') {
          title = `Опавшая листва (${count} вид(ов))`;
          desc = `Подсвечены массивы с идущим или завершённым листопадом либо голыми ветвями: ${spNames}.${zoneNote}`;
        } else if (lang === 'pt') {
          title = `Folhas no solo (${count} espécies)`;
          desc = `Destacados povoamentos em desfolhação, desfolhados ou de ramos nus: ${spNames}.${zoneNote}`;
        } else {
          title = `Fallen leaves (${count} species)`;
          desc = `Highlighting stands with active leaf drop or bare branches: ${spNames}.${zoneNote}`;
        }
        desc += unmappedNote;
      } else if (singlePheno === 'flowering') {
        icon = '🌸';
        badge = lang === 'ru' ? 'Цветение' : lang === 'pt' ? 'Floração' : 'Blooming';
        if (lang === 'ru') {
          title = `Активное цветение: ${count} вид(ов)`;
          desc = ph.mapped.length > 0 ? `Подсвечены участки цветущих видов (${spNames}).` : `Нет картируемых цветущих видов.${hiddenNote}`;
        } else if (lang === 'pt') {
          title = `Floração ativa: ${count} espécie(s)`;
          desc = ph.mapped.length > 0 ? `Destacadas as manchas com espécies em floração (${spNames}).` : `Sem espécies cartografáveis em floração.${hiddenNote}`;
        } else {
          title = `Active blooming: ${count} species`;
          desc = ph.mapped.length > 0 ? `Highlighting stands with actively blooming species (${spNames}).` : `No mappable species in bloom.${hiddenNote}`;
        }
        desc += unmappedNote;
      } else if (singlePheno === 'fruiting') {
        icon = '🌰';
        badge = lang === 'ru' ? 'Спелые плоды' : lang === 'pt' ? 'Frutificação' : 'Fruiting';
        if (lang === 'ru') {
          title = `Спелые плоды и сбор урожая: ${count} вид(ов)`;
          desc = ph.mapped.length > 0 ? `Подсвечены леса со спелыми плодами (${spNames}).` : `Нет картируемых видов со спелыми плодами.${hiddenNote}`;
        } else if (lang === 'pt') {
          title = `Fruto maduro & Colheita: ${count} espécie(s)`;
          desc = ph.mapped.length > 0 ? `Destacadas florestas com frutos maduros (${spNames}).` : `Sem espécies cartografáveis com fruto maduro.${hiddenNote}`;
        } else {
          title = `Ripe fruit & harvest: ${count} species`;
          desc = ph.mapped.length > 0 ? `Highlighting forests with ripe fruit (${spNames}).` : `No mappable species with ripe fruit.${hiddenNote}`;
        }
        desc += unmappedNote;
      } else if (singlePheno === 'foliage_green') {
        icon = '🌿';
        badge = lang === 'ru' ? 'Зелёная крона' : lang === 'pt' ? 'Copa Verde' : 'Green Canopy';
        if (lang === 'ru') {
          title = 'Зелёная и вечнозелёная крона';
          desc = `Подсвечены хвойные, эвкалипты, вечнозелёные дубы и лиственные леса, ещё зелёные хотя бы в одной высотной зоне (${spNames}).`;
        } else if (lang === 'pt') {
          title = 'Copa verde e perenifólia';
          desc = `Destacados pinhais, eucaliptais, montados perenes e folhosas ainda verdes em pelo menos uma faixa altitudinal (${spNames}).`;
        } else {
          title = 'Green and evergreen canopy';
          desc = `Highlighting pines, eucalyptus, evergreen oaks and deciduous stands still green in at least one altitude band (${spNames}).`;
        }
      }
    } else if (singleType !== 'all') {
      hasFilter = true;
      if (singleType === 'eucalyptus') {
        icon = '🍃';
        badge = 'COS 5.1.1.6';
        if (lang === 'ru') {
          title = 'Эвкалиптовые леса (Eucaliptais)';
          desc = '845 000 га лесного покрова Португалии (код DGT 5.1.1.6). Монокультура Eucalyptus globulus.';
        } else if (lang === 'pt') {
          title = 'Florestas de eucalipto (845 mil ha)';
          desc = 'Cobertura florestal de Eucalyptus globulus classificada no código DGT COS 5.1.1.6.';
        } else {
          title = 'Eucalyptus forests (845k ha)';
          desc = 'Mainland Portugal Eucalyptus globulus cover under official DGT COS code 5.1.1.6.';
        }
      } else if (singleType === 'pine') {
        icon = '🌲';
        badge = 'COS 5.1.2.x / 4.x';
        if (lang === 'ru') {
          title = 'Хвойные и сосновые леса (Pinhais)';
          desc = '890 000 га. Приморская сосна (Pinus pinaster) и средиземноморская пиния (Pinus pinea).';
        } else if (lang === 'pt') {
          title = 'Pinhais e outras resinosas (890 mil ha)';
          desc = 'Povoamentos de pinheiro-bravo e pinheiro-manso (códigos DGT 5.1.2.1–5.1.2.3, 4.x).';
        } else {
          title = 'Pine and coniferous forests (890k ha)';
          desc = 'Maritime pine and stone pine stands (DGT codes 5.1.2.1–5.1.2.3, 4.x).';
        }
      } else if (singleType === 'deciduous') {
        icon = '🍂';
        badge = 'COS 5.1.1.3 / .4 / .8';
        if (lang === 'ru') {
          title = 'Листопадные широколиственные леса';
          desc = 'Дубравы (5.1.1.3), каштановые рощи (5.1.1.4) и «прочие широколиственные» (5.1.1.8): клёны, тополя, ясени, ольха, берёза, бук, а также их агролесоводческие варианты. COS не выделяет клёны отдельно.';
        } else if (lang === 'pt') {
          title = 'Folhosas caducifólias';
          desc = 'Carvalhais (5.1.1.3), soutos (5.1.1.4) e «outras folhosas» (5.1.1.8): bordos, choupos, freixos, amieiros, vidoeiros, faias, e os respetivos sistemas agroflorestais. A COS não separa os bordos.';
        } else {
          title = 'Deciduous broadleaved forests';
          desc = 'Oak woods (5.1.1.3), chestnut groves (5.1.1.4) and "other broadleaves" (5.1.1.8): maples, poplars, ash, alder, birch, beech, plus their agroforestry variants. COS does not map maples separately.';
        }
      } else if (singleType === 'montado') {
        icon = '🌳';
        badge = 'COS 5.1.1.1 / 5.1.1.2';
        if (lang === 'ru') {
          title = 'Монтаду (Пробковый и каменный дуб)';
          desc = 'Более 1 млн га традиционной агролесоводческой экосистемы Алентежу и Алгарве (sobreirais и azinhais).';
        } else if (lang === 'pt') {
          title = 'Montados de sobreiro e azinheira (>1M ha)';
          desc = 'Sistema agroflorestal emblemático do sul e centro do país (códigos DGT 5.1.1.1, 5.1.1.2).';
        } else {
          title = 'Cork & holm oak montado (>1M ha)';
          desc = 'Iconic Iberian agroforestry system of Alentejo and Algarve (DGT 5.1.1.1, 5.1.1.2).';
        }
      } else if (singleType === 'orchard_shrub') {
        icon = '🌸';
        badge = 'COS 2.2.2.x / 5.1.1.5';
        if (lang === 'ru') {
          title = 'Плодовые сады и рожковые рощи';
          desc = 'Все сады COS 2.2.2.x (низкой и высокой плотности, шпалерные) и рощи рожкового дерева (5.1.1.5). COS не различает культуры: миндаль здесь вместе с яблонями, грушами, цитрусовыми и др. Сплошные пустоши (6.1.1.1) исключены.';
        } else if (lang === 'pt') {
          title = 'Pomares e alfarrobais';
          desc = 'Todos os pomares COS 2.2.2.x (baixa e alta densidade, em sebe) e florestas de alfarrobeira (5.1.1.5). A COS não distingue culturas: amendoais surgem a par de macieiras, pereiras, citrinos, etc. Excluída a classe de matos 6.1.1.1.';
        } else {
          title = 'Orchards & carob woodland';
          desc = 'All COS 2.2.2.x orchards (low-density, high-density, hedge) plus carob woodland (5.1.1.5). COS does not distinguish crops: almonds appear alongside apple, pear, citrus, etc. General scrubland 6.1.1.1 excluded.';
        }
      }
    } else {
      // Default: All forests
      hasFilter = false;
      icon = '🌲';
      badge = 'DGT COS 2025v1';
      if (lang === 'ru') {
        title = 'Все леса Португалии (DGT COS 2025)';
        desc = 'Отображается полный лесной фонд континентальной Португалии (~3,2 млн га). Кликните в любую точку карты для анализа участка.';
      } else if (lang === 'pt') {
        title = 'Todas as Florestas de Portugal (DGT COS 2025)';
        desc = 'Apresenta o coberto florestal oficial de Portugal Continental (~3,2M ha). Clique em qualquer ponto para consultar a parcela.';
      } else {
        title = 'All Portugal Forests (DGT COS 2025)';
        desc = 'Displaying mainland Portugal official forest cover (~3.2M ha). Click anywhere on the map to query land parcels.';
      }
    }

    iconEl.textContent = icon;
    titleEl.textContent = title;
    badgeEl.textContent = badge;
    descEl.textContent = desc;

    const actionBtn = document.getElementById('btn-explainer-action');
    if (actionBtn) {
      const codesNow = state.specificSpecies === 'all' ? getActiveCodeSet() : null;
      const showAutumnShortcut =
        state.specificSpecies === 'all' &&
        state.phenoStates.has('foliage_yellowing') &&
        Array.isArray(codesNow) &&
        codesNow.length === 0;
      if (showAutumnShortcut) {
        actionBtn.setAttribute('data-month', '10');
        actionBtn.setAttribute('data-decade', 'late');
        actionBtn.textContent = t3(
          '🍂 Перейти к концу октября (пик осени)',
          '🍂 Saltar para finais de outubro (pico)',
          '🍂 Jump to late October (autumn peak)'
        );
        actionBtn.classList.remove('hidden');
      } else {
        actionBtn.classList.add('hidden');
      }
    }

    if (resetBtn) {
      if (hasFilter) {
        resetBtn.classList.remove('hidden');
      } else {
        resetBtn.classList.add('hidden');
      }
    }

    banner.classList.toggle('auto-expanded', banner.classList.contains('warning-mode'));
  }

  // =========================================================================
  // Trilingual Updates Across Static & Dynamic UI Elements
  // =========================================================================
  function updateSeasonTag() {
    const tag = document.getElementById('tag-pheno-mode');
    if (tag) tag.textContent = formatSeasonTag(state.month, state.lang);
  }

  function syncTimeControls() {
    const selMonth = document.getElementById('select-month');
    const selDecade = document.getElementById('select-decade');
    if (selMonth) selMonth.value = String(state.month);
    if (selDecade) selDecade.value = state.decade;

    const s = UI_STRINGS[state.lang] || UI_STRINGS.ru;
    const decLabels = { early: s.decadeEarlyShort, mid: s.decadeMidShort, late: s.decadeLateShort };
    const decTitles = { early: s.decadeEarly, mid: s.decadeMid, late: s.decadeLate };
    document.querySelectorAll('.decade-seg-btn').forEach(btn => {
      const dec = btn.getAttribute('data-decade');
      const on = dec === state.decade;
      btn.classList.toggle('active', on);
      btn.setAttribute('aria-pressed', on ? 'true' : 'false');
      if (decLabels[dec]) btn.textContent = decLabels[dec];
      if (decTitles[dec]) btn.title = decTitles[dec];
    });
  }

  function updateInatStatusLabel() {
    const el = document.getElementById('txt-inat-status');
    const btn = document.getElementById('inat-status');
    if (btn) btn.classList.toggle('active', state.inatLiveEnabled);
    if (!el) return;
    if (!state.inatLiveEnabled) {
      el.textContent = t3('iNat: выкл.', 'iNat: off', 'iNat: off');
      if (btn) btn.title = t3('iNaturalist выключен (нажмите, чтобы включить)', 'iNaturalist desativado (clique para ativar)', 'iNaturalist off (click to enable)');
    } else if (inatLastCount === 'error') {
      el.textContent = t3('iNat: офлайн', 'iNat: offline', 'iNat: offline');
      if (btn) btn.title = t3('iNaturalist недоступен', 'iNaturalist indisponível', 'iNaturalist unreachable');
    } else if (typeof inatLastCount === 'number') {
      el.textContent = `iNat: ${inatLastCount}`;
      if (btn) btn.title = t3(`iNaturalist: ${inatLastCount} фото (нажмите, чтобы скрыть)`, `iNaturalist: ${inatLastCount} obs. (clique para ocultar)`, `iNaturalist: ${inatLastCount} obs. (click to hide)`);
    } else {
      el.textContent = 'iNat';
      if (btn) btn.title = t3('iNaturalist: активно (нажмите, чтобы скрыть)', 'iNaturalist: ativo (clique para ocultar)', 'iNaturalist: active (click to hide)');
    }
  }

  function jumpToPeriod(month, decade) {
    state.month = month;
    state.decade = decade;
    syncTimeControls();
    updateSeasonTag();
    updateWmsLayer();
    updateSeasonBanner();
    renderActivePhenomenonCard();
    renderLocationMarkers();
    renderSpeciesList(getFilteredSpecies());
  }

  function updateLanguage(newLang) {
    if (!UI_STRINGS[newLang]) return;

    state.lang = newLang;
    const s = UI_STRINGS[newLang];

    document.documentElement.lang = newLang === 'pt' ? 'pt-PT' : newLang;
    if (s.pageTitle) document.title = s.pageTitle;

    document.querySelectorAll('.lang-btn').forEach(btn => {
      btn.classList.toggle('active', btn.getAttribute('data-lang') === newLang);
    });

    const setText = (id, text) => {
      const el = document.getElementById(id);
      if (el && text !== undefined) el.textContent = text;
    };
    const setAttr = (id, attr, val) => {
      const el = document.getElementById(id);
      if (el && val !== undefined) el.setAttribute(attr, val);
    };

    setText('app-title', s.appTitle);
    setText('app-subtitle', s.appSubtitle);
    setText('txt-data-sources', s.dataSourcesBadge);

    const toggleSidebarBtn = document.getElementById('btn-toggle-sidebar');
    if (toggleSidebarBtn) {
      const sbLbl = state.sidebarCollapsed ? s.toggleSidebarShow : s.toggleSidebarHide;
      toggleSidebarBtn.title = sbLbl;
      toggleSidebarBtn.setAttribute('aria-label', sbLbl);
    }

    const todayBtnText = document.getElementById('txt-btn-today');
    const todayBtn = document.getElementById('btn-reset-today');
    const todayLabel = formatTodayButton(newLang);
    if (todayBtnText) todayBtnText.textContent = todayLabel;
    if (todayBtn) todayBtn.title = todayLabel;
    setText('label-month', s.labelMonth);
    setText('label-decade', s.labelDecade);
    updateSeasonTag();

    const selectMonth = document.getElementById('select-month');
    if (selectMonth) {
      const currentMonthVal = state.month;
      selectMonth.innerHTML = MONTH_NAMES[newLang].map((mName, i) => `
        <option value="${i + 1}" ${Number(currentMonthVal) === i + 1 ? 'selected' : ''}>${mName}</option>
      `).join('');
    }

    const selectDecade = document.getElementById('select-decade');
    if (selectDecade) {
      const currentDecadeVal = state.decade;
      selectDecade.innerHTML = `
        <option value="early" ${currentDecadeVal === 'early' ? 'selected' : ''}>${s.decadeEarly}</option>
        <option value="mid" ${currentDecadeVal === 'mid' ? 'selected' : ''}>${s.decadeMid}</option>
        <option value="late" ${currentDecadeVal === 'late' ? 'selected' : ''}>${s.decadeLate}</option>
      `;
    }
    syncTimeControls();

    setText('txt-mode-all', s.modeAll);
    setText('txt-mode-autumn', s.modeAutumn);
    setText('txt-mode-blooming', s.modeBlooming);
    updatePresetHints();

    setText('txt-title-forest-type', s.titleForestType);
    setText('txt-forest-all', s.forestAll);
    setText('txt-forest-eucalyptus', s.forestEucalyptus);
    setText('txt-forest-pine', s.forestPine);
    setText('txt-forest-deciduous', s.forestDeciduous);
    setText('txt-forest-montado', s.forestMontado);
    setText('txt-forest-orchard', s.forestOrchard);

    setText('txt-title-pheno-filter', s.titlePhenoFilter);
    setText('txt-pheno-all', s.phenoAll);
    setText('txt-pheno-flowering', s.phenoFlowering);
    setText('txt-pheno-fruiting', s.phenoFruiting);
    setText('txt-pheno-yellowing', s.phenoYellowing);
    setText('txt-pheno-fallen', s.phenoFallen);
    setText('txt-pheno-green', s.phenoGreen);
    setText('btn-sidebar-reset-filters', s.btnResetShort);
    setText('btn-jump-places', s.jumpPlaces);

    // Species & WMS panel
    setText('txt-title-species-filter', s.titleSpeciesFilter);
    setText('txt-title-map-layers', s.titleMapLayers);
    setText('label-specific-species', s.labelSpecificSpecies);
    setText('txt-title-active-pheno', s.titleActivePheno);
    setText('label-toggle-cos', s.labelToggleCos);
    setText('desc-wms-cos', s.descWmsCos);
    setText('label-wms-opacity', s.labelWmsOpacity);
    setText('label-toggle-cpv', s.labelToggleCpv);
    setText('desc-wms-cpv', s.descWmsCpv);
    setText('label-toggle-inat', s.labelToggleInat);
    setText('desc-inat-live', s.descInatLive);

    // Search placeholder & unified sidebar tabs
    const searchInput = document.getElementById('input-search');
    if (searchInput) searchInput.placeholder = s.searchPlaceholder;
    setText('txt-tab-filters', s.tabFilters);
    setText('txt-tab-locations', s.tabLocations);
    setText('txt-tab-species', s.tabSpecies);
    setText('txt-tab-stats', s.tabStats);

    // Map controls & hint
    setText('txt-map-hint', s.mapHint);
    const btnBasemap = document.getElementById('btn-cycle-basemap');
    if (btnBasemap) btnBasemap.title = s.basemapTitle;
    setText('txt-btn-basemap', getBaseMapName(state.baseMapIndex, newLang));
    setText('txt-btn-markers', state.markersVisible ? s.btnMarkersOn : s.btnMarkersOff);
    updateInatStatusLabel();

    // Legend
    setText('txt-legend-title', s.legendTitle);
    setText('txt-legend-markers', s.legendMarkers);
    setText('txt-legend-pheno', s.legendPheno);
    setText('txt-legend-cos', s.legendCos);
    setText('leg-euc', s.legEuc);
    setText('leg-pine', s.legPine);
    setText('leg-deciduous', s.legDeciduous);
    setText('leg-montado', s.legMontado);
    setText('leg-orchard', s.legOrchard);
    setText('leg-fol-yellow', s.legFolYellow);
    setText('leg-fol-fallen', s.legFolFallen);
    setText('leg-flowering', s.legFlowering);
    setText('leg-fruiting', s.legFruiting);
    setText('leg-cos-broadleaf', s.legCosBroadleaf);
    setText('leg-cos-conifer', s.legCosConifer);
    setText('leg-cos-montado', s.legCosMontado);
    setText('leg-cos-orchard', s.legCosOrchard);

    // Inspector
    setText('txt-inspector-title', s.inspectorTitle);
    setText('lbl-prop-name', s.lblPropName);
    setText('lbl-prop-code', s.lblPropCode);
    setText('lbl-prop-area', s.lblPropArea);
    setText('lbl-prop-coords', s.lblPropCoords);
    setText('lbl-prop-concelho', s.lblPropRegion);
    setText('txt-btn-zoom-parcel', s.btnZoomParcel);
    setText('txt-btn-gmaps-parcel', googleMapsLabel());

    // Sources Modal
    setText('txt-sources-kicker', s.sourcesKicker);
    setText('modal-sources-title', s.sourcesTitle);
    setText('txt-btn-understand', s.btnUnderstand);
    setText('src-title-cos', s.srcTitleCos);
    setText('src-title-cpv', s.srcTitleCpv);
    setText('src-title-ifn6', s.srcTitleIfn6);
    setText('src-title-inat', s.srcTitleInat);
    setText('src-title-pheno', s.srcTitlePheno);
    setText('src-title-lneg', s.srcTitleLneg);
    setText('src-title-osm', s.srcTitleOsm);
    setText('lbl-src-endpoint', s.srcEndpoint);
    setText('lbl-src-layer', s.srcLayer);
    setText('lbl-src-proj', s.srcProjection);
    setText('lbl-src-layer-cpv', s.srcLayer);
    setText('tag-src-pheno', s.srcPhenoTag);
    setText('yr-src-pheno', s.srcPhenoYear);
    setText('yr-src-osm', s.srcSnapshot);

    if (DATA.sources[0]) setText('desc-dgt-cos', DATA.sources[0].description[newLang]);
    setText('desc-dgt-cpv', s.descDgtCpv);
    if (DATA.sources[2]) setText('desc-icnf-ifn6', DATA.sources[2].description[newLang]);
    if (DATA.sources[4]) setText('desc-inat-api', DATA.sources[4].description[newLang]);
    setText('desc-pheno-model', DATA.metadata.phenologyNote[newLang]);
    setText('desc-lneg', s.descLneg);
    setText('desc-osm', s.descOsm);

    // Detail Modal static labels
    setText('lbl-box-foliage', s.lblBoxFoliage);
    setText('lbl-box-flowering', s.lblBoxFlowering);
    setText('lbl-box-fruiting', s.lblBoxFruiting);
    setText('txt-detail-pheno-chart', s.detailPhenoChart);
    setText('txt-chart-legend', s.chartLegend);
    setText('txt-detail-inat-photos', s.detailInatPhotos);
    setText('txt-btn-refresh-inat', s.btnRefreshInat);
    setText('txt-detail-sources-summary', s.detailSourcesSummary);
    setText('txt-btn-close', s.btnClose);
    setText('txt-btn-detail-gmaps', googleMapsLabel());
    setText('txt-btn-locate-map', state.selectedSpecies ? s.btnFilterSpeciesMap : s.btnLocateMap);

    // Localized aria-labels & tooltips
    setAttr('map-mode-switch', 'aria-label', s.ariaMapMode);
    setAttr('sidebar-tabs', 'aria-label', s.ariaSidebarTabs);
    setAttr('mode-section', 'aria-label', s.ariaPresets);
    setAttr('filter-forest-type', 'aria-label', s.ariaForestType);
    setAttr('filter-phenology', 'aria-label', s.ariaPheno);
    setAttr('map-legend', 'aria-label', s.ariaLegend);
    setAttr('btn-toggle-legend', 'aria-label', s.ariaLegend);
    setAttr('btn-toggle-legend', 'title', s.ariaLegend);
    setAttr('btn-open-sources', 'aria-label', s.sourcesTitle);
    setAttr('btn-open-sources', 'title', s.sourcesTitle);
    if (typeof MIN_STRINGS !== 'undefined' && MIN_STRINGS[newLang]) {
      setAttr('minerals-tabs', 'aria-label', MIN_STRINGS[newLang].minerals);
    }
    setAttr('parcel-inspector', 'aria-label', s.ariaInspector);
    setAttr('btn-close-inspector', 'aria-label', s.ariaClose);
    setAttr('btn-close-sources', 'aria-label', s.ariaClose);
    setAttr('btn-close-detail', 'aria-label', s.ariaClose);
    setAttr('btn-clear-search', 'aria-label', s.ariaClearSearch);
    setAttr('btn-clear-min-search', 'aria-label', s.ariaClearSearch);
    setAttr('btn-prev-month', 'aria-label', s.ariaPrevMonth);
    setAttr('btn-prev-month', 'title', s.ariaPrevMonth);
    setAttr('btn-next-month', 'aria-label', s.ariaNextMonth);
    setAttr('btn-next-month', 'title', s.ariaNextMonth);
    setAttr('sheet-handle', 'aria-label', s.ariaSheetHandle);
    setAttr('btn-dismiss-hint', 'aria-label', s.ariaDismissHint);
    setAttr('btn-reset-filters', 'aria-label', s.btnResetShort);
    setAttr('btn-reset-filters', 'title', s.btnResetShort);
    setAttr('btn-toggle-markers', 'title', state.markersVisible ? s.btnMarkersOn : s.btnMarkersOff);

    // Populate species select dropdown
    populateSpecificSpeciesSelect();

    // Update Season Banner, Active Phenomenon Card & Quick Pills
    updateSeasonBanner();
    renderActivePhenomenonCard();
    renderQuickSpeciesPills();
    updateFilterBadges();

    // Re-render markers & lists
    renderLocationMarkers();
    renderSpeciesList(getFilteredSpecies());
    renderStatsPanel();

    // Re-render inspected parcel in the newly selected language if active
    if (state.inspectedParcel && state.inspectedParcel.feature) {
      renderInspectedParcel(state.inspectedParcel.feature.properties, state.inspectedParcel.latlng);
    }

    // Re-render detail modal if currently open
    const modalDetail = document.getElementById('modal-detail');
    if (modalDetail && !modalDetail.classList.contains('hidden')) {
      if (state.selectedLocation) openLocationModal(state.selectedLocation.id, { skipInat: true });
      else if (state.selectedSpecies) openSpeciesModal(state.selectedSpecies.id, { skipInat: true });
    }

    // Update active layer explainer
    updateActiveLayerExplainer();
  }

  function populateSpecificSpeciesSelect() {
    const sel = document.getElementById('select-specific-species');
    if (!sel) return;

    const currentVal = state.specificSpecies || sel.value || 'all';
    let optionsHtml = `<option value="all" ${currentVal === 'all' ? 'selected' : ''}>${UI_STRINGS[state.lang].allSpeciesOption}</option>`;

    DATA.species.forEach(sp => {
      const common = sp.names[state.lang] || sp.names.pt;
      optionsHtml += `
        <option value="${sp.id}" ${currentVal === sp.id ? 'selected' : ''}>${sp.icon || '🌳'} ${common} (${sp.scientificName})</option>
      `;
    });

    sel.innerHTML = optionsHtml;
  }

  function updateSeasonBanner() {
    const summary = getSeasonalSummary(state.month, state.decade, state.lang);
    const titleEl = document.getElementById('banner-season-title');
    const descEl = document.getElementById('banner-season-desc');

    if (titleEl) titleEl.textContent = summary.title;
    if (descEl) descEl.textContent = summary.desc;
  }

  // =========================================================================
  // Minerals, Caves & Mines Mode
  // Data: geo-data.js snapshot (scripts/fetch-geodata.mjs) of LNEG SIORMINP mineral
  // occurrences (CC BY 4.0) and OpenStreetMap caves / mines (ODbL).
  // =========================================================================
  let GEO = window.FLORESTAS_GEO || { minerals: [], sites: [] };
  // LNEG shapefile import (scripts/import-lneg-shapefiles.mjs): potential-area polygons + MCE caves
  let GEO_AREAS = window.FLORESTAS_GEO_AREAS || { areas: { type: 'FeatureCollection', features: [] }, mceCaves: [] };
  let ALL_SITES = (GEO.sites || []).concat(GEO_AREAS.mceCaves || []);
  let mineralsDataLoaded = !!(window.FLORESTAS_GEO && window.FLORESTAS_GEO_AREAS);
  let mineralsLoadPromise = null;

  function loadScriptOnce(src) {
    return new Promise((resolve, reject) => {
      const existing = document.querySelector(`script[data-lazy-src="${src}"]`);
      if (existing) {
        if (existing.getAttribute('data-loaded') === 'true') {
          resolve();
        } else {
          existing.addEventListener('load', () => resolve(), { once: true });
          existing.addEventListener('error', () => reject(new Error(`Failed to load ${src}`)), { once: true });
        }
        return;
      }
      const script = document.createElement('script');
      script.src = src;
      script.async = true;
      script.setAttribute('data-lazy-src', src);
      script.onload = () => {
        script.setAttribute('data-loaded', 'true');
        resolve();
      };
      script.onerror = () => {
        script.remove();
        reject(new Error(`Failed to load ${src}`));
      };
      document.head.appendChild(script);
    });
  }

  function ensureMineralsData() {
    if (mineralsDataLoaded) return Promise.resolve();
    if (mineralsLoadPromise) return mineralsLoadPromise;
    const tasks = [];
    if (!window.FLORESTAS_GEO) tasks.push(loadScriptOnce('geo-data.js'));
    if (!window.FLORESTAS_GEO_AREAS) tasks.push(loadScriptOnce('geo-areas.js'));
    mineralsLoadPromise = Promise.all(tasks)
      .then(() => {
        GEO = window.FLORESTAS_GEO || { minerals: [], sites: [] };
        GEO_AREAS = window.FLORESTAS_GEO_AREAS || { areas: { type: 'FeatureCollection', features: [] }, mceCaves: [] };
        ALL_SITES = (GEO.sites || []).concat(GEO_AREAS.mceCaves || []);
        mineralsDataLoaded = true;
      })
      .catch(err => {
        mineralsLoadPromise = null;
        throw err;
      });
    return mineralsLoadPromise;
  }

  // LNEG 2022 "Áreas potenciais de recursos minerais", one layer per commodity group
  const AREA_GROUPS = {
    "Au_Ag_Sb": {
      "color": "#facc15",
      "ru": "Золото, серебро, сурьма",
      "pt": "Ouro, prata e antimónio",
      "en": "Gold, silver and antimony"
    },
    "Caul_AreiaSilic": {
      "color": "#fef3c7",
      "ru": "Специальные глины (каолин) и кварцевые пески",
      "pt": "Argilas especiais e areias siliciosas",
      "en": "Special clays (kaolin) and silica sands"
    },
    "Cr_Ni_Va_Talc": {
      "color": "#4ade80",
      "ru": "Хром, никель, ванадий, тальк",
      "pt": "Crómio, níquel, vanádio e talco",
      "en": "Chromium, nickel, vanadium and talc"
    },
    "Cu_Pb_Zn": {
      "color": "#f97316",
      "ru": "Медь, свинец, цинк",
      "pt": "Cobre, chumbo e zinco",
      "en": "Copper, lead and zinc"
    },
    "Fe": {
      "color": "#ef4444",
      "ru": "Железо",
      "pt": "Ferro",
      "en": "Iron"
    },
    "Qz_Feldp_Li_Be": {
      "color": "#2dd4bf",
      "ru": "Кварц, полевой шпат, литий, берилл",
      "pt": "Quartzo, feldspato, lítio e berilo",
      "en": "Quartz, feldspar, lithium and beryl"
    },
    "Salgema_Gesso": {
      "color": "#e5e7eb",
      "ru": "Каменная соль и гипс",
      "pt": "Sal-gema e gesso",
      "en": "Rock salt and gypsum"
    },
    "Uranio": {
      "color": "#a3e635",
      "ru": "Уран",
      "pt": "Urânio",
      "en": "Uranium"
    },
    "W_Sn_Ta_Nb": {
      "color": "#38bdf8",
      "ru": "Вольфрам, олово, тантал, ниобий",
      "pt": "Tungsténio, estanho, tântalo e nióbio",
      "en": "Tungsten, tin, tantalum and niobium"
    }
  };

  const AREA_I18N = {
    "substance": {
      "Ouro (Ag, Sb)": {
        "ru": "Золото (Ag, Sb)",
        "pt": "Ouro (Ag, Sb)",
        "en": "Gold (Ag, Sb)"
      },
      "Caulino e Areia Especial": {
        "ru": "Каолин и специальные пески",
        "pt": "Caulino e Areia Especial",
        "en": "Kaolin and special sand"
      },
      "Caulino": {
        "ru": "Каолин",
        "pt": "Caulino",
        "en": "Kaolin"
      },
      "Caulino, Areias Especiais e Argilas Especiais": {
        "ru": "Каолин, специальные пески и специальные глины",
        "pt": "Caulino, Areias Especiais e Argilas Especiais",
        "en": "Kaolin, special sands and special clays"
      },
      "Crómio, níquel e vanádio": {
        "ru": "Хром, никель и ванадий",
        "pt": "Crómio, níquel e vanádio",
        "en": "Chromium, nickel and vanadium"
      },
      "Crómio, níquel, vanádio e Talco": {
        "ru": "Хром, никель, ванадий и тальк",
        "pt": "Crómio, níquel, vanádio e Talco",
        "en": "Chromium, nickel, vanadium and talc"
      },
      "Zinco e Chumbo": {
        "ru": "Цинк и свинец",
        "pt": "Zinco e Chumbo",
        "en": "Zinc and lead"
      },
      "Cobre": {
        "ru": "Медь",
        "pt": "Cobre",
        "en": "Copper"
      },
      "Cobre, Chumbo e Zinco": {
        "ru": "Медь, свинец и цинк",
        "pt": "Cobre, Chumbo e Zinco",
        "en": "Copper, lead and zinc"
      },
      "Ferro": {
        "ru": "Железо",
        "pt": "Ferro",
        "en": "Iron"
      },
      "Quartzo, feldspato e lítio": {
        "ru": "Кварц, полевой шпат и литий",
        "pt": "Quartzo, feldspato e lítio",
        "en": "Quartz, feldspar and lithium"
      },
      "Quartzo, feldspato, lítio e berílio": {
        "ru": "Кварц, полевой шпат, литий и берилл",
        "pt": "Quartzo, feldspato, lítio e berílio",
        "en": "Quartz, feldspar, lithium and beryl"
      },
      "Salgema e Gesso": {
        "ru": "Каменная соль и гипс",
        "pt": "Salgema e Gesso",
        "en": "Rock salt and gypsum"
      },
      "Urânio": {
        "ru": "Уран",
        "pt": "Urânio",
        "en": "Uranium"
      },
      "Tungsténio, estanho, tântalo e nióbio": {
        "ru": "Вольфрам, олово, тантал и ниобий",
        "pt": "Tungsténio, estanho, tântalo e nióbio",
        "en": "Tungsten, tin, tantalum and niobium"
      }
    },
    "ui": {
      "areasLayer": {
        "ru": "Потенциальные зоны полезных ископаемых (LNEG 2022)",
        "pt": "Áreas potenciais de recursos minerais (LNEG 2022)",
        "en": "Mineral potential areas (LNEG 2022)"
      },
      "areasShort": {
        "ru": "Зона минерального потенциала",
        "pt": "Área de potencial mineral",
        "en": "Mineral potential area"
      },
      "areasNote": {
        "ru": "Зоны, благоприятные для формирования месторождений полезных ископаемых (LNEG, 2022). Показывают геологический потенциал, а не действующие рудники или подтверждённые запасы.",
        "pt": "Áreas favoráveis à ocorrência de depósitos minerais (LNEG, 2022). Indicam potencial geológico, não minas em exploração nem reservas confirmadas.",
        "en": "Areas favourable to the occurrence of mineral deposits (LNEG, 2022). They show geological potential, not active mines or confirmed reserves."
      },
      "mceCavesLayer": {
        "ru": "Пещеры и карстовые шахты Эштремадурского известнякового массива (LNEG)",
        "pt": "Grutas e algares do Maciço Calcário Estremenho (LNEG)",
        "en": "Caves & sinkholes of the Estremadura Limestone Massif (LNEG)"
      },
      "mceCaveShort": {
        "ru": "Пещера / карстовая шахта (LNEG, Serras de Aire e Candeeiros)",
        "pt": "Gruta / algar (LNEG, Serras de Aire e Candeeiros)",
        "en": "Cave / karst shaft (LNEG, Serras de Aire e Candeeiros)"
      },
      "unvalidated": {
        "ru": "Координаты не проверены в полевых условиях (по бумажной инвентаризации парка)",
        "pt": "Coordenadas não validadas no terreno (do inventário em papel do parque)",
        "en": "Coordinates not field-validated (from the park's paper inventory)"
      },
      "inventoryCode": {
        "ru": "Код инвентаризации",
        "pt": "Código de inventário",
        "en": "Inventory code"
      },
      "coordSource": {
        "ru": "Источник координат",
        "pt": "Fonte das coordenadas",
        "en": "Coordinate source"
      },
      "areaName": {
        "ru": "Зона",
        "pt": "Área",
        "en": "Area"
      },
      "substances": {
        "ru": "Полезные ископаемые",
        "pt": "Substâncias",
        "en": "Substances"
      },
      "unnamedArea": {
        "ru": "Безымянная зона",
        "pt": "Área sem nome",
        "en": "Unnamed area"
      }
    }
  };

  function au(key) {
    const t = AREA_I18N.ui[key];
    return t ? t[state.lang] || t.pt : key;
  }

  // EU raw-material class of each LNEG CRM2023 occurrence (2023 EU critical / strategic lists)
  const MINERAL_GROUPS = {
    critical: { color: '#f97316', ru: 'Критическое сырьё ЕС', pt: 'Matéria-prima crítica (UE)', en: 'EU critical raw material' },
    critical_strategic: { color: '#e11d48', ru: 'Критическое и стратегическое сырьё ЕС', pt: 'Crítica e estratégica (UE)', en: 'EU critical & strategic' },
    strategic: { color: '#a855f7', ru: 'Стратегическое сырьё ЕС', pt: 'Matéria-prima estratégica (UE)', en: 'EU strategic raw material' }
  };

  // Marker colour by main substance; anything not listed is grey
  const SUBSTANCE_COLORS = {
    'W': '#38bdf8',
    'Mn': '#f472b6',
    'Cu': '#f97316',
    'Feldspato': '#fde68a',
    'Sb': '#a3e635',
    'Ti': '#e2e8f0',
    'Ba': '#fbbf24',
    'Nb/Ta': '#c084fc',
    'Li': '#2dd4bf',
    'Fosfato': '#86efac',
    'As': '#ef4444',
    'Be': '#67e8f9',
    'REE': '#facc15'
  };
  const SUBSTANCE_OTHER_COLOR = '#94a3b8';

  const GEO_LAYERS = {
    minerals: { icon: '💎', color: '#2dd4bf', ru: 'Рудопроявления (LNEG)', pt: 'Ocorrências minerais (LNEG)', en: 'Mineral occurrences (LNEG)' },
    cave: { icon: '🦇', color: '#c084fc', ru: 'Пещеры (OSM)', pt: 'Grutas (OSM)', en: 'Caves (OSM)' },
    cave_mce: { icon: '🕳️', color: '#e879f9', ru: 'Пещеры и карстовые шахты (LNEG)', pt: 'Grutas e algares (LNEG)', en: 'Caves & karst shafts (LNEG)' },
    mine: { icon: '⛏️', color: '#fbbf24', ru: 'Шахты и штольни (статус не указан)', pt: 'Minas e galerias (estado desconhecido)', en: 'Mines & adits (status unknown)' },
    mine_abandoned: { icon: '🏚️', color: '#a8a29e', ru: 'Заброшенные шахты', pt: 'Minas abandonadas', en: 'Abandoned mines' }
  };

  const MIN_STRINGS = {
    ru: {
      forests: 'Леса', minerals: 'Минералы', tabFilters: 'Фильтры', areasAll: 'Все', areasNone: 'Скрыть', layers: 'Слои', groups: 'Вещества', classTitle: 'Класс сырья ЕС', genesis: 'Генезис', substance: 'Вещество',
      sort: 'Сортировка', allSubstances: 'Все вещества', allGroups: 'Все группы', results: 'Результаты',
      search: 'Название, вещество, муниципалитет…', sortName: 'По названию', sortSubstance: 'По веществу',
      sortNorth: 'С севера на юг', sortGroup: 'По группе', sortType: 'По типу объекта',
      showing: (n, total) => `Показаны первые ${n} из ${total}. Уточните фильтр, чтобы увидеть остальные.`,
      none: 'Ничего не найдено для выбранных фильтров.',
      appliesNote: 'Фильтры по веществу и классу относятся к рудопроявлениям LNEG; шахты из OSM учитываются по тегу ресурса, пещеры при выборе вещества скрываются. Набор LNEG CRM2023 охватывает критическое и стратегическое сырьё ЕС (вольфрам, литий, медь и др.), а не все полезные ископаемые.',
      main: 'Основное вещество', all: 'Все вещества', category: 'Категория', size: 'Размер', place: 'Муниципалитет',
      lnegSheet: 'Карточка LNEG', mindat: 'Искать на Mindat', osm: 'Объект в OpenStreetMap', unnamed: 'Без названия',
      resource: 'Ресурс', access: 'Доступ',
      safety: 'Заброшенные шахты и пещеры опасны: обвалы, вертикальные стволы, газы. Не входите без снаряжения и разрешения.',
      explTitle: n => `Минералы, пещеры и шахты: ${n} объектов`,
      explDesc: (m, c, cm, mi, ab, d1, d2) => `${m} рудопроявлений критического сырья (LNEG CRM2023 / SIORMINP, снимок ${d1}), ${cm} пещер и карстовых шахт LNEG MCE, ${c} пещер OSM, ${mi} шахт и ${ab} заброшенных выработок (снимок OSM ${d2}). Лесные полигоны DGT скрыты.`,
      source: (d1, d2) => `Источники: LNEG — CRM2023 / SIORMINP (CC BY 4.0, ${d1}); © участники OpenStreetMap (ODbL, ${d2}). OSM неполон: отсутствие точки не означает отсутствие объекта.`,
      loading: 'Загрузка данных о минералах...',
      loadError: 'Не удалось загрузить данные о минералах.'
    },
    pt: {
      forests: 'Florestas', minerals: 'Minerais', tabFilters: 'Filtros', areasAll: 'Todas', areasNone: 'Ocultar', layers: 'Camadas', groups: 'Substâncias', classTitle: 'Classe UE', genesis: 'Génese', substance: 'Substância',
      sort: 'Ordenar', allSubstances: 'Todas as substâncias', allGroups: 'Todos os grupos', results: 'Resultados',
      search: 'Nome, substância, concelho…', sortName: 'Por nome', sortSubstance: 'Por substância',
      sortNorth: 'De norte a sul', sortGroup: 'Por grupo', sortType: 'Por tipo de local',
      showing: (n, total) => `A mostrar os primeiros ${n} de ${total}. Refine o filtro para ver os restantes.`,
      none: 'Sem resultados para os filtros escolhidos.',
      appliesNote: 'Os filtros de substância e classe aplicam-se às ocorrências LNEG; minas do OSM entram pelo recurso indicado; grutas ficam ocultas quando se escolhe uma substância. O mapa LNEG CRM2023 abrange as matérias-primas críticas e estratégicas da UE (tungsténio, lítio, cobre, etc.), não todos os recursos minerais.',
      main: 'Substância principal', all: 'Substâncias', category: 'Categoria', size: 'Dimensão', place: 'Concelho',
      lnegSheet: 'Ficha LNEG', mindat: 'Pesquisar no Mindat', osm: 'Ver no OpenStreetMap', unnamed: 'Sem nome',
      resource: 'Recurso', access: 'Acesso',
      safety: 'Minas abandonadas e grutas são perigosas: derrocadas, poços verticais, gases. Não entre sem equipamento e autorização.',
      explTitle: n => `Minerais, grutas e minas: ${n} locais`,
      explDesc: (m, c, cm, mi, ab, d1, d2) => `${m} ocorrências minerais de matérias-primas críticas (LNEG CRM2023 / SIORMINP, recolha ${d1}), ${cm} grutas/algares LNEG MCE, ${c} grutas OSM, ${mi} minas e ${ab} minas abandonadas (recolha OSM ${d2}). Polígonos florestais DGT ocultos.`,
      source: (d1, d2) => `Fontes: LNEG — CRM2023 / SIORMINP (CC BY 4.0, ${d1}); © contribuidores OpenStreetMap (ODbL, ${d2}). O OSM é incompleto: a ausência de um ponto não significa ausência do local.`,
      loading: 'A carregar dados de minerais...',
      loadError: 'Não foi possível carregar os dados de minerais.'
    },
    en: {
      forests: 'Forests', minerals: 'Minerals', tabFilters: 'Filters', areasAll: 'All', areasNone: 'Hide', layers: 'Layers', groups: 'Substances', classTitle: 'EU raw-material class', genesis: 'Genesis', substance: 'Substance',
      sort: 'Sort by', allSubstances: 'All substances', allGroups: 'All groups', results: 'Results',
      search: 'Name, substance, municipality…', sortName: 'Name', sortSubstance: 'Substance',
      sortNorth: 'North to south', sortGroup: 'Group', sortType: 'Site type',
      showing: (n, total) => `Showing the first ${n} of ${total}. Narrow the filter to see the rest.`,
      none: 'Nothing matches the selected filters.',
      appliesNote: 'Substance and class filters apply to LNEG occurrences; OSM mines match through their resource tag; caves are hidden while a substance is selected. The LNEG CRM2023 map covers EU critical and strategic raw materials (tungsten, lithium, copper, etc.), not every mineral resource.',
      main: 'Main substance', all: 'Substances', category: 'Category', size: 'Size', place: 'Municipality',
      lnegSheet: 'LNEG record', mindat: 'Search on Mindat', osm: 'View on OpenStreetMap', unnamed: 'Unnamed',
      resource: 'Resource', access: 'Access',
      safety: 'Abandoned mines and caves are dangerous: collapses, vertical shafts, bad air. Do not enter without equipment and permission.',
      explTitle: n => `Minerals, caves & mines: ${n} sites`,
      explDesc: (m, c, cm, mi, ab, d1, d2) => `${m} mineral occurrences of critical raw materials (LNEG CRM2023 / SIORMINP, snapshot ${d1}), ${cm} LNEG MCE caves/shafts, ${c} OSM caves, ${mi} mines and ${ab} abandoned mines (OSM snapshot ${d2}). DGT forest polygons hidden.`,
      source: (d1, d2) => `Sources: LNEG — CRM2023 / SIORMINP (CC BY 4.0, ${d1}); © OpenStreetMap contributors (ODbL, ${d2}). OSM is incomplete: a missing point does not mean a missing site.`,
      loading: 'Loading minerals data...',
      loadError: 'Failed to load minerals data.'
    }
  };

  // Trilingual labels for raw LNEG / OSM attribute values (pt = LNEG original wording)
  const MIN_VALUE_I18N = {
    "size": {
      "Ocorrência": {
        "ru": "Проявление",
        "pt": "Ocorrência",
        "en": "Occurrence"
      },
      "Pequena": {
        "ru": "Малое",
        "pt": "Pequena",
        "en": "Small"
      },
      "Média": {
        "ru": "Среднее",
        "pt": "Média",
        "en": "Medium"
      },
      "Grande": {
        "ru": "Крупное",
        "pt": "Grande",
        "en": "Large"
      }
    },
    "genesis": {
      "Magmática/Hidrotermal - Aplo-Pegmatítica": {
        "ru": "Магматический/гидротермальный – аплитово-пегматитовый",
        "pt": "Magmática/Hidrotermal - Aplo-Pegmatítica",
        "en": "Magmatic/hydrothermal – aplite-pegmatite"
      },
      "Hidrotermal - Hidrotermal": {
        "ru": "Гидротермальный – гидротермальный",
        "pt": "Hidrotermal - Hidrotermal",
        "en": "Hydrothermal – hydrothermal"
      },
      "Magmática/Hidrotermal - Epigenética": {
        "ru": "Магматический/гидротермальный – эпигенетический",
        "pt": "Magmática/Hidrotermal - Epigenética",
        "en": "Magmatic/hydrothermal – epigenetic"
      },
      "Hidrotermal - Outros Depósitos Vulcanogénicos": {
        "ru": "Гидротермальный – прочие вулканогенные месторождения",
        "pt": "Hidrotermal - Outros Depósitos Vulcanogénicos",
        "en": "Hydrothermal – other volcanogenic deposits"
      },
      "Processos Superficiais - Depósitos Aluvionares": {
        "ru": "Поверхностные процессы – аллювиальные россыпи",
        "pt": "Processos Superficiais - Depósitos Aluvionares",
        "en": "Surface processes – alluvial deposits"
      },
      "Processos Superficiais - Enriquecimento Supergénico": {
        "ru": "Поверхностные процессы – супергенное обогащение",
        "pt": "Processos Superficiais - Enriquecimento Supergénico",
        "en": "Surface processes – supergene enrichment"
      },
      "Metamórfica/Hidrotermal - Associada a Corredores de Deformação": {
        "ru": "Метаморфический/гидротермальный – связанный с зонами деформации",
        "pt": "Metamórfica/Hidrotermal - Associada a Corredores de Deformação",
        "en": "Metamorphic/hydrothermal – associated with shear zones"
      },
      "Hidrotermal - Sulfuretos Maciços Vulcanogénicos": {
        "ru": "Гидротермальный – массивные вулканогенные сульфидные руды",
        "pt": "Hidrotermal - Sulfuretos Maciços Vulcanogénicos",
        "en": "Hydrothermal – volcanogenic massive sulphides"
      },
      "Magmática/Hidrotermal - Hidrotermal Ba": {
        "ru": "Магматический/гидротермальный – гидротермальный барит (Ba)",
        "pt": "Magmática/Hidrotermal - Hidrotermal Ba",
        "en": "Magmatic/hydrothermal – hydrothermal barite (Ba)"
      },
      "Magmática/Hidrotermal - Skarns": {
        "ru": "Магматический/гидротермальный – скарны",
        "pt": "Magmática/Hidrotermal - Skarns",
        "en": "Magmatic/hydrothermal – skarns"
      },
      "Processos Superficiais - Precipitados Químicos": {
        "ru": "Поверхностные процессы – химические осадки",
        "pt": "Processos Superficiais - Precipitados Químicos",
        "en": "Surface processes – chemical precipitates"
      },
      "Magmática - Ortomagmática": {
        "ru": "Магматический – ортомагматический",
        "pt": "Magmática - Ortomagmática",
        "en": "Magmatic – orthomagmatic"
      },
      "Metamórfica/Hidrotermal - Metamorfismo": {
        "ru": "Метаморфический/гидротермальный – метаморфизм",
        "pt": "Metamórfica/Hidrotermal - Metamorfismo",
        "en": "Metamorphic/hydrothermal – metamorphism"
      },
      "Magmática/Hidrotermal, Epigenética": {
        "ru": "Магматический/гидротермальный, эпигенетический",
        "pt": "Magmática/Hidrotermal, Epigenética",
        "en": "Magmatic/hydrothermal, epigenetic"
      },
      "Metamórfica/Hidrotermal - Greissen": {
        "ru": "Метаморфический/гидротермальный – грейзен",
        "pt": "Metamórfica/Hidrotermal - Greissen",
        "en": "Metamorphic/hydrothermal – greisen"
      },
      "Processos Superficiais - Detrítica": {
        "ru": "Поверхностные процессы – обломочные россыпи",
        "pt": "Processos Superficiais - Detrítica",
        "en": "Surface processes – detrital"
      },
      "Processos Superficiais - Depósito aluvionar/eluvionar": {
        "ru": "Поверхностные процессы – аллювиальные/элювиальные россыпи",
        "pt": "Processos Superficiais - Depósito aluvionar/eluvionar",
        "en": "Surface processes – alluvial/eluvial deposit"
      },
      "Processos Superficiais - Meteorização": {
        "ru": "Поверхностные процессы – выветривание",
        "pt": "Processos Superficiais - Meteorização",
        "en": "Surface processes – weathering"
      },
      "Metamórfica/Hidrotermal - Processos Metassomáticos": {
        "ru": "Метаморфический/гидротермальный – метасоматические процессы",
        "pt": "Metamórfica/Hidrotermal - Processos Metassomáticos",
        "en": "Metamorphic/hydrothermal – metasomatic processes"
      }
    },
    "substance": {
      "W": {
        "ru": "Вольфрам (W)",
        "pt": "Tungsténio (W)",
        "en": "Tungsten (W)"
      },
      "Mn": {
        "ru": "Марганец (Mn)",
        "pt": "Manganês (Mn)",
        "en": "Manganese (Mn)"
      },
      "Feldspato": {
        "ru": "Полевой шпат",
        "pt": "Feldspato",
        "en": "Feldspar"
      },
      "Cu": {
        "ru": "Медь (Cu)",
        "pt": "Cobre (Cu)",
        "en": "Copper (Cu)"
      },
      "Ti": {
        "ru": "Титан (Ti)",
        "pt": "Titânio (Ti)",
        "en": "Titanium (Ti)"
      },
      "Sb": {
        "ru": "Сурьма (Sb)",
        "pt": "Antimónio (Sb)",
        "en": "Antimony (Sb)"
      },
      "Ba": {
        "ru": "Барий (Ba), барит",
        "pt": "Bário (Ba), baritina",
        "en": "Barium (Ba), barite"
      },
      "Nb/Ta": {
        "ru": "Ниобий/тантал (Nb/Ta)",
        "pt": "Nióbio/Tântalo (Nb/Ta)",
        "en": "Niobium/tantalum (Nb/Ta)"
      },
      "Fosfato": {
        "ru": "Фосфат",
        "pt": "Fosfato",
        "en": "Phosphate"
      },
      "Li": {
        "ru": "Литий (Li)",
        "pt": "Lítio (Li)",
        "en": "Lithium (Li)"
      },
      "As": {
        "ru": "Мышьяк (As)",
        "pt": "Arsénio (As)",
        "en": "Arsenic (As)"
      },
      "REE": {
        "ru": "Редкоземельные элементы (REE)",
        "pt": "Elementos de terras raras (REE)",
        "en": "Rare-earth elements (REE)"
      },
      "Feldspato + Be": {
        "ru": "Полевой шпат + бериллий (Be)",
        "pt": "Feldspato + Berílio (Be)",
        "en": "Feldspar + beryllium (Be)"
      },
      "Be": {
        "ru": "Бериллий (Be)",
        "pt": "Berílio (Be)",
        "en": "Beryllium (Be)"
      },
      "Grafite": {
        "ru": "Графит",
        "pt": "Grafite",
        "en": "Graphite"
      },
      "Ni": {
        "ru": "Никель (Ni)",
        "pt": "Níquel (Ni)",
        "en": "Nickel (Ni)"
      },
      "Co": {
        "ru": "Кобальт (Co)",
        "pt": "Cobalto (Co)",
        "en": "Cobalt (Co)"
      },
      "V": {
        "ru": "Ванадий (V)",
        "pt": "Vanádio (V)",
        "en": "Vanadium (V)"
      },
      "Bi": {
        "ru": "Висмут (Bi)",
        "pt": "Bismuto (Bi)",
        "en": "Bismuth (Bi)"
      },
      "Ge": {
        "ru": "Германий (Ge)",
        "pt": "Germânio (Ge)",
        "en": "Germanium (Ge)"
      },
      "An": {
        "ru": "An (неизвестно)",
        "pt": "An (desconhecido)",
        "en": "An (unknown)"
      }
    },
    "resource": {
      "limestone": {
        "ru": "Известняк",
        "pt": "Calcário",
        "en": "Limestone"
      },
      "iron_ore": {
        "ru": "Железная руда",
        "pt": "Minério de ferro",
        "en": "Iron ore"
      },
      "water": {
        "ru": "Вода",
        "pt": "Água",
        "en": "Water"
      },
      "etain": {
        "ru": "Олово",
        "pt": "Estanho",
        "en": "Tin"
      },
      "copper": {
        "ru": "Медь",
        "pt": "Cobre",
        "en": "Copper"
      },
      "copper;silver;gold": {
        "ru": "Медь, серебро, золото",
        "pt": "Cobre, prata, ouro",
        "en": "Copper, silver, gold"
      },
      "coal": {
        "ru": "Уголь",
        "pt": "Carvão",
        "en": "Coal"
      },
      "gold": {
        "ru": "Золото",
        "pt": "Ouro",
        "en": "Gold"
      },
      "water;limestone": {
        "ru": "Вода, известняк",
        "pt": "Água, calcário",
        "en": "Water, limestone"
      },
      "cuprite": {
        "ru": "Куприт",
        "pt": "Cuprite",
        "en": "Cuprite"
      },
      "gold;antimony": {
        "ru": "Золото, сурьма",
        "pt": "Ouro, antimónio",
        "en": "Gold, antimony"
      },
      "lead;tin": {
        "ru": "Свинец, олово",
        "pt": "Chumbo, estanho",
        "en": "Lead, tin"
      },
      "pyrite": {
        "ru": "Пирит",
        "pt": "Pirite",
        "en": "Pyrite"
      },
      "tungsten": {
        "ru": "Вольфрам",
        "pt": "Tungsténio",
        "en": "Tungsten"
      },
      "água": {
        "ru": "Вода",
        "pt": "Água",
        "en": "Water"
      },
      "coper;iron;gold;silver": {
        "ru": "Медь, железо, золото, серебро",
        "pt": "Cobre, ferro, ouro, prata",
        "en": "Copper, iron, gold, silver"
      }
    },
    "access": {
      "no": {
        "ru": "Нет доступа",
        "pt": "Sem acesso",
        "en": "No access"
      },
      "yes": {
        "ru": "Доступ открыт",
        "pt": "Acesso livre",
        "en": "Public access"
      },
      "customers": {
        "ru": "Только для клиентов",
        "pt": "Apenas clientes",
        "en": "Customers only"
      },
      "permissive": {
        "ru": "Допускается (с разрешения владельца)",
        "pt": "Permitido (revogável)",
        "en": "Permissive (revocable)"
      },
      "private": {
        "ru": "Частный доступ",
        "pt": "Privado",
        "en": "Private"
      },
      "permit": {
        "ru": "По пропуску",
        "pt": "Mediante autorização",
        "en": "Permit required"
      }
    }
  };

  function tv(section, raw) {
    const t = MIN_VALUE_I18N[section] && MIN_VALUE_I18N[section][raw];
    return t ? t[state.lang] || t.pt : raw;
  }

  const MIN_LIST_LIMIT = 300;
  let geoLayerGroup = null;
  let geoRenderer = null;

  function escapeHtml(s) {
    return String(s == null ? '' : s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  }

  // "Cu, Zn; Pb" → ['Cu', 'Zn', 'Pb']
  function splitSubstances(m) {
    return (m.substances || m.main || '')
      .split(/\s*,\s*/)
      .map(x => x.trim())
      .filter(Boolean);
  }

  // English element / mineral word used to match OSM resource tags, e.g. 'Cu' → 'copper'
  function substanceKeyword(sub) {
    const t = MIN_VALUE_I18N.substance[sub];
    return t ? t.en.replace(/\s*\(.*\)\s*/g, '').split(/[,/+]/)[0].trim().toLowerCase() : sub.toLowerCase();
  }

  function geoKindOf(item) {
    return item.kind || 'minerals';
  }

  function hasActiveMineralsFilter() {
    const f = state.minerals;
    return (
      Object.values(f.layers).some(v => !v) ||
      f.areaGroups !== null ||
      f.group !== 'all' ||
      f.substance !== 'all' ||
      f.query.trim() !== ''
    );
  }

  function getFilteredGeo() {
    const f = state.minerals;
    const q = normSearch(f.query.trim());
    const matchesQuery = item => {
      if (!q) return true;
      const fields = [
        item.name,
        item.code,
        item.area,
        item.substances,
        item.municipality,
        item.district,
        item.resource
      ];
      if (item.substances || item.main) {
        splitSubstances(item).forEach(sub => {
          const t = MIN_VALUE_I18N.substance[sub];
          if (t) fields.push(t.ru, t.pt, t.en);
        });
      }
      if (item.resource) {
        const rt = MIN_VALUE_I18N.resource[item.resource];
        if (rt) fields.push(rt.ru, rt.pt, rt.en);
      }
      return fields.some(v => v && normSearch(v).indexOf(q) !== -1);
    };

    const minerals = !f.layers.minerals ? [] : GEO.minerals.filter(m => {
      if (f.group !== 'all' && m.group !== f.group) return false;
      if (f.substance !== 'all' && splitSubstances(m).indexOf(f.substance) === -1) return false;
      return matchesQuery(m);
    });
    const subWord = f.substance === 'all' ? null : normSearch(substanceKeyword(f.substance));
    const sites = ALL_SITES.filter(s => {
      if (!f.layers[s.kind] || !matchesQuery(s)) return false;
      if (!subWord) return true;
      if (!s.resource) return false;
      const resEn = normSearch(MIN_VALUE_I18N.resource[s.resource] ? MIN_VALUE_I18N.resource[s.resource].en : s.resource);
      return resEn.indexOf(subWord) !== -1;
    });
    return minerals.concat(sites);
  }

  function sortGeo(items) {
    const lang = state.lang;
    if (state.minerals.sort === 'north') return items.slice().sort((a, b) => b.lat - a.lat);
    const key = {
      name: it => it.name || '\uffff',
      substance: it => (it.main ? tv('substance', it.main) : it.resource ? tv('resource', it.resource) : '\uffff'),
      group: it => (it.group ? MINERAL_GROUPS[it.group][lang] : '\uffff'),
      type: it => GEO_LAYERS[geoKindOf(it)][lang]
    }[state.minerals.sort] || (it => it.name || '\uffff');
    return items.slice().sort((a, b) => key(a).localeCompare(key(b), lang) || (a.name || '').localeCompare(b.name || '', lang));
  }

  function substanceColor(sub) {
    return SUBSTANCE_COLORS[sub] || SUBSTANCE_OTHER_COLOR;
  }

  function geoColor(item) {
    return item.kind ? GEO_LAYERS[item.kind].color : substanceColor(item.main);
  }

  function geoPopupHtml(item) {
    const s = MIN_STRINGS[state.lang];
    const kind = geoKindOf(item);
    const name = item.name || s.unnamed;
    const row = (label, val) => (val ? `<div class="geo-pop-row"><span>${label}</span><strong>${escapeHtml(val)}</strong></div>` : '');
    const typeLabel = item.group ? MINERAL_GROUPS[item.group][state.lang] : kind === 'cave_mce' ? au('mceCaveShort') : GEO_LAYERS[kind][state.lang];
    const typeColor = item.group ? MINERAL_GROUPS[item.group].color : GEO_LAYERS[kind].color;
    const links = [`<a href="${googleMapsUrl(item.lat, item.lng)}" target="_blank" rel="noopener">📍 ${googleMapsLabel()} ↗</a>`];
    const safeLink = safeHttpUrl(item.link);
    if (safeLink) {
      links.push(`<a href="${escapeHtml(safeLink)}" target="_blank" rel="noopener">${s.lnegSheet} ↗</a>`);
    }
    if (item.osm) {
      links.push(`<a href="https://www.openstreetmap.org/${escapeHtml(item.osm)}" target="_blank" rel="noopener">${s.osm} ↗</a>`);
    }
    if (item.wikipedia) {
      const wpMatch = String(item.wikipedia).match(/^([a-z]{2,3}):(.+)$/i);
      if (wpMatch) {
        const wpUrl = `https://${wpMatch[1].toLowerCase()}.wikipedia.org/wiki/${encodeURIComponent(wpMatch[2].trim().replace(/ /g, '_'))}`;
        links.push(`<a href="${escapeHtml(wpUrl)}" target="_blank" rel="noopener">Wikipedia ↗</a>`);
      }
    }
    if (item.name && kind !== 'cave' && kind !== 'cave_mce') {
      links.push(`<a href="https://www.mindat.org/search.php?search=${encodeURIComponent(item.name)}" target="_blank" rel="noopener">${s.mindat} ↗</a>`);
    }
    return `
      <div class="geo-popup">
        <div class="geo-pop-type" style="color:${typeColor}">${GEO_LAYERS[kind].icon} ${escapeHtml(typeLabel)}</div>
        <div class="geo-pop-name">${escapeHtml(name)}</div>
        ${row(s.main, item.main && tv('substance', item.main))}
        ${item.substances && item.substances !== item.main ? row(s.all, splitSubstances(item).map(x => tv('substance', x)).join(', ')) : ''}
        ${row(s.size, item.size && tv('size', item.size))}
        ${row(s.genesis, item.genesis && tv('genesis', item.genesis))}
        ${row(s.resource, item.resource && tv('resource', item.resource))}
        ${row(s.access, item.access && tv('access', item.access))}
        ${kind === 'cave_mce' ? row(au('inventoryCode'), item.code) + row(au('areaName'), item.area) + row(au('coordSource'), item.coordSource) : ''}
        ${kind === 'cave_mce' && item.validated === false ? `<div class="geo-pop-note">ℹ️ ${au('unvalidated')}</div>` : ''}
        ${row(s.place, [item.municipality, item.district].filter(Boolean).join(', '))}
        <div class="geo-pop-coords">${item.lat.toFixed(4)}° N, ${Math.abs(item.lng).toFixed(4)}° W</div>
        ${kind !== 'minerals' ? `<div class="geo-pop-warning">⚠️ ${s.safety}</div>` : ''}
        <div class="geo-pop-links">${links.join('')}</div>
      </div>`;
  }

  const geoMarkerById = new Map();

  let areasLayer = null;

  function areaGroupVisible(g) {
    return state.minerals.areaGroups === null || state.minerals.areaGroups.has(g);
  }

  function areaPopupHtml(p, center) {
    const g = AREA_GROUPS[p.group];
    const sub = AREA_I18N.substance[p.substance];
    const mapsLink = center
      ? `<div class="geo-pop-links"><a href="${googleMapsUrl(center.lat, center.lng)}" target="_blank" rel="noopener">📍 ${googleMapsLabel()} ↗</a></div>`
      : '';
    return `
      <div class="geo-popup">
        <div class="geo-pop-type" style="color:${g.color}">🗺️ ${escapeHtml(au('areasShort'))}</div>
        <div class="geo-pop-name">${escapeHtml(p.name || au('unnamedArea'))}</div>
        <div class="geo-pop-row"><span>${escapeHtml(au('substances'))}</span><strong>${escapeHtml(sub ? sub[state.lang] || p.substance : p.substance || g[state.lang])}</strong></div>
        <div class="geo-pop-note">${escapeHtml(au('areasNote'))}</div>
        ${mapsLink}
      </div>`;
  }

  function getGeoRenderer() {
    if (!geoRenderer) {
      geoRenderer = L.canvas({ padding: 0.3 });
    }
    return geoRenderer;
  }

  function renderAreasLayer() {
    if (!map) return;
    if (areasLayer) map.removeLayer(areasLayer);
    const feats = GEO_AREAS.areas.features.filter(f => areaGroupVisible(f.properties.group));
    areasLayer = L.geoJSON({ type: 'FeatureCollection', features: feats }, {
      renderer: getGeoRenderer(),
      style: f => {
        const c = AREA_GROUPS[f.properties.group].color;
        return { color: c, weight: 1.5, opacity: 0.9, fillColor: c, fillOpacity: 0.22 };
      },
      onEachFeature: (f, layer) => layer.bindPopup(() => {
        const b = typeof layer.getBounds === 'function' ? layer.getBounds() : null;
        const center = b && b.isValid && b.isValid() ? b.getCenter() : null;
        return areaPopupHtml(f.properties, center);
      }, { maxWidth: 300, className: 'geo-leaflet-popup' })
    });
    if (state.mapMode === 'minerals') {
      areasLayer.addTo(map);
      areasLayer.bringToBack();
    }
  }

  function renderGeoLayer() {
    if (!map) return;
    const renderer = getGeoRenderer();
    if (!geoLayerGroup) {
      geoLayerGroup = L.layerGroup();
    }
    geoLayerGroup.clearLayers();
    geoMarkerById.clear();

    getFilteredGeo().forEach(item => {
      const isSite = !!item.kind;
      const marker = L.circleMarker([item.lat, item.lng], {
        renderer: renderer,
        radius: isSite ? 6 : 4.5,
        color: isSite ? '#0b1410' : 'rgba(0,0,0,0.55)',
        weight: isSite ? 2 : 1,
        fillColor: geoColor(item),
        fillOpacity: 0.9
      });
      marker.bindPopup(() => geoPopupHtml(item), { maxWidth: 300, className: 'geo-leaflet-popup' });
      marker.addTo(geoLayerGroup);
      geoMarkerById.set(item, marker);
    });
    if (areasLayer && map.hasLayer(areasLayer)) {
      areasLayer.bringToBack();
    }
  }

  function renderMineralsPanel(opts) {
    const s = MIN_STRINGS[state.lang];
    const f = state.minerals;

    const counts = { minerals: GEO.minerals.length, cave: 0, cave_mce: 0, mine: 0, mine_abandoned: 0 };
    ALL_SITES.forEach(x => { counts[x.kind] = (counts[x.kind] || 0) + 1; });

    const layersEl = document.getElementById('min-layer-toggles');
    if (layersEl) {
      layersEl.innerHTML = Object.keys(GEO_LAYERS).map(k => `
        <button class="forest-filter-btn min-layer-btn ${f.layers[k] ? 'active' : ''}" data-geo-layer="${k}" aria-pressed="${f.layers[k]}">
          <span class="color-dot" style="background:${GEO_LAYERS[k].color}"></span>
          <span class="pill-name">${GEO_LAYERS[k].icon} ${GEO_LAYERS[k][state.lang]}</span>
          <span class="count-badge">${counts[k] || 0}</span>
        </button>`).join('');
    }

    const groupCounts = {};
    GEO.minerals.forEach(m => { groupCounts[m.group] = (groupCounts[m.group] || 0) + 1; });
    const groupsEl = document.getElementById('min-group-filters');
    if (groupsEl) {
      groupsEl.innerHTML = [`
        <button class="forest-filter-btn min-group-btn ${f.group === 'all' ? 'active' : ''}" data-geo-group="all">
          <span class="pill-name">${s.allGroups}</span><span class="count-badge">${GEO.minerals.length}</span>
        </button>`].concat(Object.keys(MINERAL_GROUPS).filter(g => groupCounts[g]).map(g => `
        <button class="forest-filter-btn min-group-btn ${f.group === g ? 'active' : ''}" data-geo-group="${g}">
          <span class="color-dot" style="background:${MINERAL_GROUPS[g].color}"></span>
          <span class="pill-name">${MINERAL_GROUPS[g][state.lang]}</span>
          <span class="count-badge">${groupCounts[g]}</span>
        </button>`)).join('');
    }

    const areasEl = document.getElementById('min-area-filters');
    if (areasEl) {
      const areaCounts = {};
      GEO_AREAS.areas.features.forEach(ft => { areaCounts[ft.properties.group] = (areaCounts[ft.properties.group] || 0) + 1; });
      const allOn = f.areaGroups === null;
      const noneOn = f.areaGroups !== null && f.areaGroups.size === 0;
      areasEl.innerHTML = `
        <div class="min-area-actions">
          <button type="button" class="btn-pill-action ${allOn ? 'active' : ''}" data-geo-areas="all">${s.areasAll}</button>
          <button type="button" class="btn-pill-action ${noneOn ? 'active' : ''}" data-geo-areas="none">${s.areasNone}</button>
        </div>
        <div class="chips-wrap">` + Object.keys(AREA_GROUPS).filter(g => areaCounts[g]).map(g => `
        <button type="button" class="forest-filter-btn min-area-btn ${areaGroupVisible(g) ? 'active' : ''}" data-geo-area="${g}" aria-pressed="${areaGroupVisible(g)}">
          <span class="area-swatch" style="background:${AREA_GROUPS[g].color}"></span>
          <span class="pill-name">${escapeHtml(AREA_GROUPS[g][state.lang])}</span>
          <span class="count-badge">${areaCounts[g]}</span>
        </button>`).join('') + `</div>`;
    }

    const subsEl = document.getElementById('min-substance-filters');
    if (subsEl) {
      // Substances present in the chosen EU class, most common first
      const inClass = GEO.minerals.filter(m => f.group === 'all' || m.group === f.group);
      const c = {};
      inClass.forEach(m => new Set(splitSubstances(m)).forEach(x => { c[x] = (c[x] || 0) + 1; }));
      const subs = Object.keys(c).sort((x, y) => c[y] - c[x] || x.localeCompare(y));
      if (f.substance !== 'all' && !c[f.substance]) f.substance = 'all';
      subsEl.innerHTML = [`
        <button type="button" class="forest-filter-btn min-sub-btn ${f.substance === 'all' ? 'active' : ''}" data-geo-substance="all">
          <span class="pill-name">${s.allSubstances}</span><span class="count-badge">${inClass.length}</span>
        </button>`].concat(subs.map(x => `
        <button type="button" class="forest-filter-btn min-sub-btn ${f.substance === x ? 'active' : ''}" data-geo-substance="${escapeHtml(x)}">
          <span class="color-dot" style="background:${substanceColor(x)}"></span>
          <span class="pill-name">${escapeHtml(tv('substance', x))}</span>
          <span class="count-badge">${c[x]}</span>
        </button>`)).join('');
    }

    const sortSel = document.getElementById('select-min-sort');
    if (sortSel) {
      sortSel.innerHTML = [['name', s.sortName], ['substance', s.sortSubstance], ['group', s.sortGroup], ['north', s.sortNorth], ['type', s.sortType]]
        .map(([v, l]) => `<option value="${v}" ${v === f.sort ? 'selected' : ''}>${l}</option>`).join('');
    }

    const searchEl = document.getElementById('input-min-search');
    if (searchEl) searchEl.placeholder = s.search;

    [['txt-min-areas-title', au('areasLayer')], ['txt-min-layers-title', s.layers], ['txt-min-groups-title', s.groups], ['txt-min-class-title', s.classTitle], ['label-min-sort', s.sort], ['txt-min-tab-filters', s.tabFilters], ['txt-min-results', s.results]]
      .forEach(([id, txt]) => { const el = document.getElementById(id); if (el) el.textContent = txt; });
    const noteEl = document.getElementById('txt-min-source-note');
    if (noteEl) noteEl.textContent = `${s.appliesNote} ${s.source(GEO.mineralsFetchedAt || '—', GEO.sitesFetchedAt || '—')}`;

    updateFilterBadges();
    if (!opts || !opts.skipList) renderMineralsList();
  }

  function renderMineralsList() {
    const s = MIN_STRINGS[state.lang];
    const listEl = document.getElementById('list-minerals');
    const countEl = document.getElementById('count-min-results');
    const items = sortGeo(getFilteredGeo());
    if (countEl) countEl.textContent = items.length;
    if (!listEl) return;

    if (items.length === 0) {
      listEl.innerHTML = `<div class="list-placeholder"><p>${s.none}</p></div>`;
      return;
    }
    const shown = items.slice(0, MIN_LIST_LIMIT);
    listEl.innerHTML = shown.map((it, i) => {
      const kind = geoKindOf(it);
      const sub = it.main ? tv('substance', it.main) : it.resource ? tv('resource', it.resource) : GEO_LAYERS[kind][state.lang];
      const place = [it.municipality, it.district].filter(Boolean).join(', ');
      return `
        <button class="geo-list-item" data-geo-index="${i}">
          <span class="geo-list-dot" style="background:${geoColor(it)}"></span>
          <span class="geo-list-body">
            <span class="geo-list-name">${GEO_LAYERS[kind].icon} ${escapeHtml(it.name || s.unnamed)}</span>
            <span class="geo-list-meta">${escapeHtml(sub)}${place ? ' · ' + escapeHtml(place) : ''}</span>
          </span>
        </button>`;
    }).join('') + (items.length > MIN_LIST_LIMIT ? `<p class="min-list-more">${s.showing(MIN_LIST_LIMIT, items.length)}</p>` : '');
    listEl._geoItems = shown;
  }

  function updateMineralsExplainer() {
    const s = MIN_STRINGS[state.lang];
    const banner = document.getElementById('active-layer-explainer');
    const items = getFilteredGeo();
    const c = { minerals: 0, cave: 0, cave_mce: 0, mine: 0, mine_abandoned: 0 };
    items.forEach(it => { c[geoKindOf(it)] = (c[geoKindOf(it)] || 0) + 1; });
    banner.classList.toggle('warning-mode', items.length === 0);
    banner.classList.toggle('auto-expanded', items.length === 0);
    document.getElementById('explainer-icon').textContent = '💎';
    document.getElementById('explainer-title').textContent = s.explTitle(items.length);
    document.getElementById('explainer-badge').textContent = 'LNEG CRM2023 · OSM';
    const nAreas = GEO_AREAS.areas.features.filter(ft => areaGroupVisible(ft.properties.group)).length;
    document.getElementById('explainer-desc').textContent = `${au('areasLayer')}: ${nAreas}. ` +
      s.explDesc(c.minerals, c.cave, c.cave_mce, c.mine, c.mine_abandoned, GEO.mineralsFetchedAt || '—', GEO.sitesFetchedAt || '—');
    const actionBtn = document.getElementById('btn-explainer-action');
    if (actionBtn) actionBtn.classList.add('hidden');
    const resetBtn = document.getElementById('btn-reset-filters');
    if (resetBtn) resetBtn.classList.toggle('hidden', !hasActiveMineralsFilter());
  }

  function setMineralsTab(tabKey, opts) {
    const key = tabKey === 'results' ? 'results' : 'filters';
    state.minerals.activeTab = key;
    const btnFilters = document.getElementById('tab-min-filters');
    const btnResults = document.getElementById('tab-min-results');
    const panelFilters = document.getElementById('min-panel-filters');
    const panelResults = document.getElementById('min-panel-results');
    if (btnFilters) {
      btnFilters.classList.toggle('active', key === 'filters');
      btnFilters.setAttribute('aria-selected', key === 'filters' ? 'true' : 'false');
    }
    if (btnResults) {
      btnResults.classList.toggle('active', key === 'results');
      btnResults.setAttribute('aria-selected', key === 'results' ? 'true' : 'false');
    }
    if (panelFilters) panelFilters.classList.toggle('hidden', key !== 'filters');
    if (panelResults) panelResults.classList.toggle('hidden', key !== 'results');
    const scroller = document.querySelector('#sidebar .sidebar-scrollable');
    if (scroller) scroller.scrollTop = 0;
    if ((!opts || !opts.keepSheet) && isMobileLayout() && sheetState === 'peek') {
      setSheetState('half');
    }
  }

  function refreshMinerals() {
    renderGeoLayer();
    renderMineralsList();
    updateMineralsExplainer();
  }

  function setMapMode(mode) {
    if (!map || (mode !== 'forests' && mode !== 'minerals')) return;
    state.mapMode = mode;
    const isMin = mode === 'minerals';
    document.body.classList.toggle('map-mode-minerals', isMin);
    document.querySelectorAll('.map-mode-btn').forEach(btn => {
      const on = btn.getAttribute('data-map-mode') === mode;
      btn.classList.toggle('active', on);
      btn.setAttribute('aria-selected', on ? 'true' : 'false');
    });
    const panel = document.getElementById('minerals-panel');
    if (panel) panel.classList.toggle('hidden', !isMin);
    const minHead = document.getElementById('minerals-sticky-head');
    if (minHead) minHead.classList.toggle('hidden', !isMin);

    const allForestLayers = [cosOverviewLayer, wmsLayer, cpvLayer, locationsLayerGroup, inatLayerGroup, highlightParcelLayer].filter(Boolean);
    const nonWmsForestLayers = [locationsLayerGroup, inatLayerGroup, highlightParcelLayer].filter(Boolean);
    if (isMin) {
      if (inatMapAbort) { inatMapAbort.abort(); inatMapAbort = null; }
      inatMapReqId++;
      if (parcelAbort) { parcelAbort.abort(); parcelAbort = null; }
      parcelReqId++;
      setWmsLoadingState(false);
      allForestLayers.forEach(l => {
        if (map.hasLayer(l)) map.removeLayer(l);
      });
      const inspector = document.getElementById('parcel-inspector');
      if (inspector) inspector.classList.add('hidden');
      setMineralsTab(state.minerals.activeTab || 'filters', { keepSheet: true });

      if (mineralsDataLoaded) {
        renderMineralsPanel({ skipList: true });
        renderAreasLayer();
        renderGeoLayer();
        geoLayerGroup.addTo(map);
        renderMineralsList();
        updateMineralsExplainer();
      } else {
        const s = MIN_STRINGS[state.lang];
        const explTitle = document.getElementById('explainer-title');
        const explBadge = document.getElementById('explainer-badge');
        const explDesc = document.getElementById('explainer-desc');
        const explIcon = document.getElementById('explainer-icon');
        if (explIcon) explIcon.textContent = '💎';
        if (explTitle) explTitle.textContent = s.loading;
        if (explBadge) explBadge.textContent = 'LNEG · OSM';
        if (explDesc) explDesc.textContent = '';
        const listEl = document.getElementById('list-minerals');
        if (listEl) {
          listEl.innerHTML = `<div class="list-placeholder"><div class="spinner-sm"></div><p>${escapeHtml(s.loading)}</p></div>`;
        }
        ensureMineralsData()
          .then(() => {
            if (state.mapMode !== 'minerals') return;
            renderMineralsPanel({ skipList: true });
            renderAreasLayer();
            renderGeoLayer();
            geoLayerGroup.addTo(map);
            renderMineralsList();
            updateMineralsExplainer();
            measureSheetPeek();
          })
          .catch(err => {
            console.warn('Failed to load minerals datasets:', err);
            if (state.mapMode !== 'minerals') return;
            const cur = MIN_STRINGS[state.lang];
            const tEl = document.getElementById('explainer-title');
            const lEl = document.getElementById('list-minerals');
            if (tEl) tEl.textContent = cur.loadError;
            if (lEl) lEl.innerHTML = `<div class="list-placeholder"><p>${escapeHtml(cur.loadError)}</p></div>`;
          });
      }
    } else {
      if (geoLayerGroup && map.hasLayer(geoLayerGroup)) map.removeLayer(geoLayerGroup);
      if (areasLayer && map.hasLayer(areasLayer)) map.removeLayer(areasLayer);
      if (geoRenderer && map.hasLayer(geoRenderer)) map.removeLayer(geoRenderer);
      nonWmsForestLayers.forEach(l => {
        if (!map.hasLayer(l)) l.addTo(map);
      });
      updateWmsLayer();
      updateCpvLayer();
      updateActiveLayerExplainer();
    }
    measureSheetPeek();
  }

  function bindMineralsEvents() {
    document.querySelectorAll('.map-mode-btn').forEach(btn => {
      btn.addEventListener('click', () => setMapMode(btn.getAttribute('data-map-mode')));
    });

    const tabMinFilters = document.getElementById('tab-min-filters');
    const tabMinResults = document.getElementById('tab-min-results');
    if (tabMinFilters) tabMinFilters.addEventListener('click', () => setMineralsTab('filters'));
    if (tabMinResults) tabMinResults.addEventListener('click', () => setMineralsTab('results'));

    const panel = document.getElementById('minerals-panel');
    if (!panel) return;

    panel.addEventListener('click', e => {
      const layerBtn = e.target.closest('[data-geo-layer]');
      const groupBtn = e.target.closest('[data-geo-group]');
      const subBtn = e.target.closest('[data-geo-substance]');
      const areaBtn = e.target.closest('[data-geo-area]');
      const areasBtn = e.target.closest('[data-geo-areas]');
      const listBtn = e.target.closest('[data-geo-index]');
      if (layerBtn) {
        const k = layerBtn.getAttribute('data-geo-layer');
        state.minerals.layers[k] = !state.minerals.layers[k];
        renderMineralsPanel({ skipList: true });
        refreshMinerals();
      } else if (groupBtn) {
        state.minerals.group = groupBtn.getAttribute('data-geo-group');
        renderMineralsPanel({ skipList: true });
        refreshMinerals();
        collapseSheetOnMobile();
      } else if (areaBtn || areasBtn) {
        if (areasBtn) {
          state.minerals.areaGroups = areasBtn.getAttribute('data-geo-areas') === 'all' ? null : new Set();
        } else {
          const g = areaBtn.getAttribute('data-geo-area');
          const set = state.minerals.areaGroups === null ? new Set(Object.keys(AREA_GROUPS)) : state.minerals.areaGroups;
          if (set.has(g)) set.delete(g); else set.add(g);
          state.minerals.areaGroups = set.size === Object.keys(AREA_GROUPS).length ? null : set;
        }
        renderMineralsPanel({ skipList: true });
        renderAreasLayer();
        renderMineralsList();
        updateMineralsExplainer();
      } else if (subBtn) {
        state.minerals.substance = subBtn.getAttribute('data-geo-substance');
        renderMineralsPanel({ skipList: true });
        refreshMinerals();
        collapseSheetOnMobile();
      } else if (listBtn) {
        const items = document.getElementById('list-minerals')._geoItems || [];
        const item = items[Number(listBtn.getAttribute('data-geo-index'))];
        const marker = item && geoMarkerById.get(item);
        if (item) {
          collapseSheetOnMobile();
          map.setView([item.lat, item.lng], Math.max(map.getZoom(), 12), { animate: true });
          if (marker) setTimeout(() => marker.openPopup(), 350);
        }
      }
    });

    const sortSel = document.getElementById('select-min-sort');
    if (sortSel) {
      sortSel.addEventListener('change', () => {
        state.minerals.sort = sortSel.value;
        renderMineralsList();
        if (state.minerals.activeTab !== 'results') setMineralsTab('results');
      });
    }
    const search = document.getElementById('input-min-search');
    const clearMinBtn = document.getElementById('btn-clear-min-search');
    if (search) {
      let t = null;
      search.addEventListener('focus', () => {
        if (isMobileLayout() && sheetState === 'peek') setSheetState('half');
      });
      search.addEventListener('input', () => {
        if (clearMinBtn) clearMinBtn.classList.toggle('hidden', !search.value);
        if (search.value.trim() && state.minerals.activeTab !== 'results') {
          setMineralsTab('results');
        }
        clearTimeout(t);
        t = setTimeout(() => {
          state.minerals.query = search.value;
          refreshMinerals();
        }, 200);
      });
    }
    if (clearMinBtn && search) {
      clearMinBtn.addEventListener('click', () => {
        search.value = '';
        state.minerals.query = '';
        clearMinBtn.classList.add('hidden');
        refreshMinerals();
        search.focus();
      });
    }
  }

  function updateMineralsLanguage() {
    const s = MIN_STRINGS[state.lang];
    const f = document.getElementById('txt-map-forests');
    const m = document.getElementById('txt-map-minerals');
    if (f) f.textContent = s.forests;
    if (m) m.textContent = s.minerals;
    if (state.mapMode === 'minerals') {
      if (!mineralsDataLoaded) {
        const explTitle = document.getElementById('explainer-title');
        if (explTitle) explTitle.textContent = s.loading;
        return;
      }
      renderMineralsPanel();
      if (geoLayerGroup) geoLayerGroup.eachLayer(l => l.isPopupOpen() && l.closePopup());
      if (areasLayer) areasLayer.eachLayer(l => l.isPopupOpen() && l.closePopup());
      updateMineralsExplainer();
    }
  }

  // =========================================================================
  // Mobile Bottom Sheet
  // =========================================================================
  const mobileQuery = window.matchMedia('(max-width: 768px)');
  let sheetState = 'peek';

  function isMobileLayout() {
    return mobileQuery.matches;
  }

  function setSheetState(next) {
    const sidebar = document.getElementById('sidebar');
    const handle = document.getElementById('sheet-handle');
    if (!sidebar) return;
    sheetState = next;
    sidebar.classList.toggle('sheet-half', next === 'half');
    sidebar.classList.toggle('sheet-full', next === 'full');
    if (handle) handle.setAttribute('aria-expanded', next === 'peek' ? 'false' : 'true');
    if (next === 'peek') {
      const scroller = sidebar.querySelector('.sidebar-scrollable');
      if (scroller) scroller.scrollTop = 0;
    }
  }

  function collapseSheetOnMobile() {
    if (isMobileLayout() && sheetState !== 'peek') setSheetState('peek');
  }

  // Collapsed height = grab handle + pinned controls, so key controls stay one tap away
  function measureSheetPeek() {
    const sidebar = document.getElementById('sidebar');
    const pickers = document.querySelector(state.mapMode === 'minerals' ? '#minerals-sticky-head' : '#date-card .decade-segmented');
    if (!sidebar || !pickers || !isMobileLayout()) return;
    const prev = sidebar.style.transform;
    sidebar.style.transform = 'none';
    const peek = Math.ceil(pickers.getBoundingClientRect().bottom - sidebar.getBoundingClientRect().top + 12);
    sidebar.style.transform = prev;
    if (peek > 60 && peek < 320) {
      document.documentElement.style.setProperty('--sheet-peek', `${peek}px`);
    }
  }

  function initMobileSheet() {
    const sidebar = document.getElementById('sidebar');
    const handle = document.getElementById('sheet-handle');
    if (!sidebar || !handle) return;

    measureSheetPeek();
    window.addEventListener('resize', measureSheetPeek);
    mobileQuery.addEventListener('change', () => {
      setSheetState('peek');
      measureSheetPeek();
    });

    // Drag the handle (or the collapsed top bar) to resize; a short tap toggles
    let startY = 0;
    let startOffset = 0;
    let dragging = false;
    let moved = false;

    const currentOffset = () => {
      const m = new DOMMatrixReadOnly(getComputedStyle(sidebar).transform);
      return m.m42;
    };

    const onDown = e => {
      if (!isMobileLayout()) return;
      // In the collapsed sheet only the handle and header area start a drag
      if (e.currentTarget !== handle && (sheetState !== 'peek' || e.target.closest('select, button, input'))) return;
      dragging = true;
      moved = false;
      startY = e.clientY;
      startOffset = currentOffset();
      sidebar.classList.add('sheet-dragging');
      if (e.currentTarget.setPointerCapture) e.currentTarget.setPointerCapture(e.pointerId);
    };

    const onMove = e => {
      if (!dragging) return;
      const dy = e.clientY - startY;
      if (Math.abs(dy) > 6) moved = true;
      const maxOffset = sidebar.offsetHeight;
      const y = Math.min(Math.max(startOffset + dy, 0), maxOffset);
      sidebar.style.transform = `translateY(${y}px)`;
    };

    const onUp = e => {
      if (!dragging) return;
      dragging = false;
      sidebar.classList.remove('sheet-dragging');
      const endOffset = currentOffset();
      sidebar.style.transform = '';
      if (!moved) {
        if (e.currentTarget === handle) setSheetState(sheetState === 'peek' ? 'half' : 'peek');
        return;
      }
      const h = sidebar.offsetHeight;
      const velocity = e.clientY - startY;
      // Snap to the nearest state, biased by drag direction
      const ratio = endOffset / h;
      let next;
      if (velocity < -40) next = ratio < 0.3 ? 'full' : 'half';
      else if (velocity > 40) next = ratio > 0.55 ? 'peek' : 'half';
      else next = ratio < 0.22 ? 'full' : ratio < 0.7 ? 'half' : 'peek';
      setSheetState(next);
    };

    [handle, sidebar.querySelector('#date-card .date-bar-top'), sidebar.querySelector('#minerals-sticky-head')].forEach(el => {
      if (!el) return;
      el.addEventListener('pointerdown', onDown);
      el.addEventListener('pointermove', onMove);
      el.addEventListener('pointerup', onUp);
      el.addEventListener('pointercancel', onUp);
    });

    // Picking a filter on a phone should show its effect on the map right away
    sidebar.addEventListener('click', e => {
      if (e.target.closest('.mode-tab, .active-species-pill, .species-pill-chip') && !e.target.closest('#minerals-panel')) {
        setTimeout(collapseSheetOnMobile, 150);
      }
    });

    handle.addEventListener('keydown', e => {
      if (e.key === 'Enter' || e.key === ' ') {
        e.preventDefault();
        setSheetState(sheetState === 'peek' ? 'half' : 'peek');
      }
    });
  }

  // =========================================================================
  // Event Listeners Binding
  // =========================================================================
  function bindEvents() {
    // Mobile bottom sheet (the sidebar on narrow screens)
    initMobileSheet();
    const btnToggleSidebar = document.getElementById('btn-toggle-sidebar');
    if (btnToggleSidebar) {
      btnToggleSidebar.addEventListener('click', () => {
        if (isMobileLayout()) {
          setSheetState(sheetState === 'peek' ? 'half' : 'peek');
          return;
        }
        state.sidebarCollapsed = !state.sidebarCollapsed;
        document.body.classList.toggle('sidebar-collapsed', state.sidebarCollapsed);
        btnToggleSidebar.setAttribute('aria-expanded', state.sidebarCollapsed ? 'false' : 'true');
        const s = UI_STRINGS[state.lang] || UI_STRINGS.ru;
        const lbl = state.sidebarCollapsed ? s.toggleSidebarShow : s.toggleSidebarHide;
        btnToggleSidebar.title = lbl;
        btnToggleSidebar.setAttribute('aria-label', lbl);
        setTimeout(() => { if (map) map.invalidateSize(); }, 260);
      });
    }

    // Explainer collapses to 1 line by default; click or Enter/Space expands full details
    const explainer = document.getElementById('active-layer-explainer');
    if (explainer) {
      explainer.addEventListener('click', e => {
        if (e.target.closest('#btn-reset-filters, #btn-explainer-action')) return;
        explainer.classList.toggle('expanded');
      });
      explainer.addEventListener('keydown', e => {
        if (e.key === 'Enter' || e.key === ' ') {
          if (e.target.closest('#btn-reset-filters, #btn-explainer-action')) return;
          e.preventDefault();
          explainer.classList.toggle('expanded');
        }
      });
    }

    // Dismiss bottom-center parcel click hint pill
    const btnDismissHint = document.getElementById('btn-dismiss-hint');
    if (btnDismissHint) {
      btnDismissHint.addEventListener('click', () => {
        const hintEl = document.getElementById('map-hint-instruction');
        if (hintEl) hintEl.classList.add('hidden');
      });
    }

    // Explainer quick action (e.g. jump to late October when yellowing has 0 matches)
    const btnExplainerAction = document.getElementById('btn-explainer-action');
    if (btnExplainerAction) {
      btnExplainerAction.addEventListener('click', () => {
        const targetMonth = parseInt(btnExplainerAction.getAttribute('data-month'), 10);
        const targetDecade = btnExplainerAction.getAttribute('data-decade');
        if (!targetMonth || !targetDecade) return;
        jumpToPeriod(targetMonth, targetDecade);
      });
    }

    // Language Buttons
    document.querySelectorAll('.lang-btn').forEach(btn => {
      btn.addEventListener('click', () => {
        const lang = btn.getAttribute('data-lang');
        updateLanguage(lang);
        updateMineralsLanguage();
        measureSheetPeek();
      });
    });

    // Reset to Today (live date)
    const btnResetToday = document.getElementById('btn-reset-today');
    if (btnResetToday) {
      btnResetToday.addEventListener('click', () => {
        const td = getTodayDateInfo();
        state.month = td.month;
        state.decade = td.decade;
        state.specificSpecies = 'all';

        const selSp = document.getElementById('select-specific-species');
        if (selSp) selSp.value = 'all';
        syncTimeControls();

        syncFilterButtons();
        updateSeasonTag();
        updateWmsLayer();
        updateSeasonBanner();
        renderActivePhenomenonCard();
        renderQuickSpeciesPills();
        renderLocationMarkers();
        renderSpeciesList(getFilteredSpecies());
        updateFilterBadges();
        if (state.inatLiveEnabled && state.mapMode === 'forests') {
          loadInatObservations();
        }
      });
    }

    // Month Stepper Arrows
    const btnPrevMonth = document.getElementById('btn-prev-month');
    const btnNextMonth = document.getElementById('btn-next-month');
    if (btnPrevMonth) {
      btnPrevMonth.addEventListener('click', () => {
        const prev = state.month === 1 ? 12 : state.month - 1;
        jumpToPeriod(prev, state.decade);
      });
    }
    if (btnNextMonth) {
      btnNextMonth.addEventListener('click', () => {
        const next = state.month === 12 ? 1 : state.month + 1;
        jumpToPeriod(next, state.decade);
      });
    }

    // Month Selector
    const selectMonth = document.getElementById('select-month');
    if (selectMonth) {
      selectMonth.addEventListener('change', e => {
        state.month = parseInt(e.target.value, 10);
        syncTimeControls();
        updateSeasonTag();
        updateWmsLayer();
        updateSeasonBanner();
        renderActivePhenomenonCard();
        renderLocationMarkers();
        renderSpeciesList(getFilteredSpecies());
      });
    }

    // Decade Segmented Buttons + Synced Select
    document.querySelectorAll('.decade-seg-btn').forEach(btn => {
      btn.addEventListener('click', () => {
        const dec = btn.getAttribute('data-decade');
        if (dec) jumpToPeriod(state.month, dec);
      });
    });

    const selectDecade = document.getElementById('select-decade');
    if (selectDecade) {
      selectDecade.addEventListener('change', e => {
        state.decade = e.target.value;
        syncTimeControls();
        updateWmsLayer();
        updateSeasonBanner();
        renderActivePhenomenonCard();
        renderLocationMarkers();
        renderSpeciesList(getFilteredSpecies());
      });
    }

    // Expandable Season Summary Strip
    const seasonBanner = document.getElementById('season-summary-banner');
    if (seasonBanner) {
      seasonBanner.addEventListener('click', () => {
        const expanded = seasonBanner.classList.toggle('expanded');
        seasonBanner.setAttribute('aria-expanded', expanded ? 'true' : 'false');
      });
    }

    // Preset tabs: set the chips below (visibly) instead of hidden modes
    document.querySelectorAll('.mode-tab').forEach(tab => {
      tab.addEventListener('click', () => {
        const preset = FILTER_PRESETS[tab.getAttribute('data-mode')];
        if (!preset) return;
        state.forestTypes = new Set(preset.types);
        state.phenoStates = new Set(preset.phenos);
        state.specificSpecies = 'all';
        const sel = document.getElementById('select-specific-species');
        if (sel) sel.value = 'all';
        applyFilters({ flash: true });
      });
    });

    // Forest type chips (multi-select, combine with phenology)
    document.querySelectorAll('#filter-forest-type .forest-filter-btn').forEach(btn => {
      btn.addEventListener('click', () => {
        const type = btn.getAttribute('data-type');
        if (type === 'all') state.forestTypes = new Set();
        else if (state.forestTypes.has(type)) state.forestTypes.delete(type);
        else state.forestTypes.add(type);
        state.specificSpecies = 'all';
        const sel = document.getElementById('select-specific-species');
        if (sel) sel.value = 'all';
        applyFilters();
      });
    });

    // Phenology chips (multi-select, combine with forest type)
    document.querySelectorAll('#filter-phenology .pheno-filter-btn').forEach(btn => {
      btn.addEventListener('click', () => {
        const pheno = btn.getAttribute('data-pheno');
        if (pheno === 'all') state.phenoStates = new Set();
        else if (state.phenoStates.has(pheno)) state.phenoStates.delete(pheno);
        else state.phenoStates.add(pheno);
        state.specificSpecies = 'all';
        const sel = document.getElementById('select-specific-species');
        if (sel) sel.value = 'all';
        applyFilters();
      });
    });

    // Specific Species Dropdown
    const selectSpecSpecies = document.getElementById('select-specific-species');
    if (selectSpecSpecies) {
      selectSpecSpecies.addEventListener('change', e => {
        filterBySpecies(e.target.value);
      });
    }

    // Explainer & Sidebar Reset Buttons
    const btnResetFilters = document.getElementById('btn-reset-filters');
    if (btnResetFilters) {
      btnResetFilters.addEventListener('click', () => {
        resetAllFilters();
      });
    }
    const btnSidebarReset = document.getElementById('btn-sidebar-reset-filters');
    if (btnSidebarReset) {
      btnSidebarReset.addEventListener('click', () => {
        resetAllFilters();
      });
    }

    // WMS Layer Toggle
    const toggleWmsCos = document.getElementById('toggle-wms-cos');
    if (toggleWmsCos) {
      toggleWmsCos.addEventListener('change', e => {
        state.wmsEnabled = e.target.checked;
        updateWmsLayer();
        updateFilterBadges();
      });
    }

    // WMS COS Opacity Slider
    const rangeOpacity = document.getElementById('range-wms-opacity');
    const valOpacity = document.getElementById('val-wms-opacity');
    if (rangeOpacity) {
      rangeOpacity.addEventListener('input', e => {
        const pct = parseInt(e.target.value, 10);
        state.wmsOpacity = Math.max(0.2, Math.min(1, pct / 100));
        if (valOpacity) valOpacity.textContent = `${pct}%`;
        if (cosOverviewLayer) cosOverviewLayer.setOpacity(state.wmsOpacity);
        if (wmsLayer) wmsLayer.setOpacity(state.wmsOpacity);
        updateFilterBadges();
      });
    }

    // DGT CPV Vegetation Loss Layer Toggle (off by default)
    const toggleWmsCpv = document.getElementById('toggle-wms-cpv');
    if (toggleWmsCpv) {
      toggleWmsCpv.addEventListener('change', e => {
        state.cpvEnabled = e.target.checked;
        updateCpvLayer();
        updateFilterBadges();
      });
    }

    // iNaturalist Live Toggle (sidebar + map toolbar button)
    const toggleInatLive = document.getElementById('toggle-inat-live');
    if (toggleInatLive) {
      toggleInatLive.addEventListener('change', e => {
        state.inatLiveEnabled = e.target.checked;
        if (state.inatLiveEnabled) {
          loadInatObservations();
        } else {
          if (inatMapAbort) { inatMapAbort.abort(); inatMapAbort = null; }
          inatMapReqId++;
          inatLastCount = null;
          if (inatLayerGroup) inatLayerGroup.clearLayers();
          updateInatStatusLabel();
        }
        updateFilterBadges();
      });
    }

    const inatStatusBtn = document.getElementById('inat-status');
    if (inatStatusBtn && toggleInatLive) {
      inatStatusBtn.addEventListener('click', () => {
        toggleInatLive.checked = !toggleInatLive.checked;
        toggleInatLive.dispatchEvent(new Event('change'));
      });
    }

    // Map Marker Visibility Toggle Button
    const btnToggleMarkers = document.getElementById('btn-toggle-markers');
    if (btnToggleMarkers) {
      btnToggleMarkers.addEventListener('click', () => {
        state.markersVisible = !state.markersVisible;
        btnToggleMarkers.classList.toggle('active', state.markersVisible);
        const s = UI_STRINGS[state.lang];
        const lblText = state.markersVisible ? s.btnMarkersOn : s.btnMarkersOff;
        const lbl = document.getElementById('txt-btn-markers');
        if (lbl) lbl.textContent = lblText;
        btnToggleMarkers.title = lblText;
        renderLocationMarkers();
      });
    }

    // Base Map Switcher
    const btnCycleBasemap = document.getElementById('btn-cycle-basemap');
    if (btnCycleBasemap) {
      btnCycleBasemap.addEventListener('click', cycleBaseMap);
    }

    // Search Input & Clear Button
    const searchInput = document.getElementById('input-search');
    const btnClearSearch = document.getElementById('btn-clear-search');
    if (searchInput) {
      searchInput.addEventListener('input', e => {
        state.searchQuery = e.target.value;
        if (btnClearSearch) btnClearSearch.classList.toggle('hidden', !e.target.value);
        renderLocationMarkers();
        renderSpeciesList(getFilteredSpecies());
      });
    }
    if (btnClearSearch && searchInput) {
      btnClearSearch.addEventListener('click', () => {
        searchInput.value = '';
        state.searchQuery = '';
        btnClearSearch.classList.add('hidden');
        renderLocationMarkers();
        renderSpeciesList(getFilteredSpecies());
        searchInput.focus();
      });
    }

    // Delegated clicks for Locations (quick-locate pin + modal) and Species lists
    const listLocEl = document.getElementById('list-locations');
    if (listLocEl) {
      listLocEl.addEventListener('click', e => {
        const locateBtn = e.target.closest('[data-locate-id]');
        if (locateBtn) {
          const loc = DATA.getLocationById(locateBtn.getAttribute('data-locate-id'));
          if (loc && map) {
            collapseSheetOnMobile();
            map.setView([loc.lat, loc.lng], Math.max(map.getZoom(), 11), { animate: true });
            const marker = locationMarkers[loc.id];
            if (marker) setTimeout(() => marker.openPopup(), 350);
          }
          return;
        }
        const card = e.target.closest('[data-loc-id]');
        if (card) openLocationModal(card.getAttribute('data-loc-id'));
      });
    }
    const listSpEl = document.getElementById('list-species');
    if (listSpEl) {
      listSpEl.addEventListener('click', e => {
        const card = e.target.closest('[data-sp-id]');
        if (card) openSpeciesModal(card.getAttribute('data-sp-id'));
      });
    }

    // Delegated clicks for IFN6 clickable species bars
    const statsContentEl = document.getElementById('stats-content');
    if (statsContentEl) {
      statsContentEl.addEventListener('click', e => {
        const btn = e.target.closest('[data-stat-sp]');
        if (btn) filterBySpecies(btn.getAttribute('data-stat-sp'));
      });
    }

    // Unified 4-Tab Sidebar Navigation (Filters / Places / Species / IFN6)
    const tabBtnFilters = document.getElementById('tab-btn-filters');
    const tabBtnLoc = document.getElementById('tab-btn-locations');
    const tabBtnSp = document.getElementById('tab-btn-species');
    const tabBtnSt = document.getElementById('tab-btn-stats');
    const panelFilters = document.getElementById('panel-filters');
    const resultsSection = document.getElementById('sidebar-results');
    const searchWrap = document.getElementById('forest-search-wrap');
    const listLoc = document.getElementById('list-locations');
    const listSp = document.getElementById('list-species');
    const panelSt = document.getElementById('panel-stats');

    function setActiveTab(tabKey, opts) {
      const key = ['filters', 'locations', 'species', 'stats'].indexOf(tabKey) !== -1 ? tabKey : 'filters';
      state.activeTab = key;
      [[tabBtnFilters, 'filters'], [tabBtnLoc, 'locations'], [tabBtnSp, 'species'], [tabBtnSt, 'stats']].forEach(([b, k]) => {
        if (!b) return;
        const on = k === key;
        b.classList.toggle('active', on);
        b.setAttribute('aria-selected', on ? 'true' : 'false');
      });

      if (panelFilters) panelFilters.classList.toggle('hidden', key !== 'filters');
      if (resultsSection) resultsSection.classList.toggle('hidden', key === 'filters');
      if (searchWrap) searchWrap.classList.toggle('hidden', key !== 'locations' && key !== 'species');

      [listLoc, listSp, panelSt].forEach(p => p && p.classList.add('hidden'));
      if (key === 'locations') {
        if (listLoc) listLoc.classList.remove('hidden');
        if (sidebarTabDirty.locations) renderLocationsList(getFilteredLocations());
      } else if (key === 'species') {
        if (listSp) listSp.classList.remove('hidden');
        if (sidebarTabDirty.species) renderSpeciesList(getFilteredSpecies());
      } else if (key === 'stats') {
        if (panelSt) panelSt.classList.remove('hidden');
        if (sidebarTabDirty.stats) renderStatsPanel();
      }

      const scroller = document.querySelector('#sidebar .sidebar-scrollable');
      if (scroller) scroller.scrollTop = 0;
      if ((!opts || !opts.keepSheet) && isMobileLayout() && sheetState === 'peek') {
        setSheetState('half');
      }
    }

    if (tabBtnFilters) tabBtnFilters.addEventListener('click', () => setActiveTab('filters'));
    if (tabBtnLoc) tabBtnLoc.addEventListener('click', () => setActiveTab('locations'));
    if (tabBtnSp) tabBtnSp.addEventListener('click', () => setActiveTab('species'));
    if (tabBtnSt) tabBtnSt.addEventListener('click', () => setActiveTab('stats'));

    const btnJumpPlaces = document.getElementById('btn-jump-places');
    if (btnJumpPlaces) btnJumpPlaces.addEventListener('click', () => setActiveTab('locations'));

    // Legend Toggle
    const legendEl = document.getElementById('map-legend');
    const legendHeader = document.getElementById('legend-header');
    const btnToggleLegend = document.getElementById('btn-toggle-legend');
    if (legendHeader && legendEl) {
      legendHeader.addEventListener('click', () => {
        const collapsed = legendEl.classList.toggle('collapsed');
        if (btnToggleLegend) btnToggleLegend.setAttribute('aria-expanded', collapsed ? 'false' : 'true');
      });
    }

    // Parcel Inspector Close & Zoom
    const btnCloseInspector = document.getElementById('btn-close-inspector');
    const inspectorEl = document.getElementById('parcel-inspector');
    if (btnCloseInspector && inspectorEl) {
      btnCloseInspector.addEventListener('click', () => {
        inspectorEl.classList.add('hidden');
        state.inspectedParcel = null;
        if (highlightParcelLayer && map) {
          map.removeLayer(highlightParcelLayer);
          highlightParcelLayer = null;
        }
      });
    }

    const btnZoomParcel = document.getElementById('btn-zoom-parcel');
    if (btnZoomParcel) {
      btnZoomParcel.addEventListener('click', () => {
        if (!state.inspectedParcel || !map) return;
        if (highlightParcelLayer && typeof highlightParcelLayer.getBounds === 'function') {
          const bounds = highlightParcelLayer.getBounds();
          if (bounds && bounds.isValid && bounds.isValid()) {
            map.fitBounds(bounds, { maxZoom: 16, padding: [40, 40], animate: true });
            return;
          }
        }
        if (state.inspectedParcel.latlng) {
          map.setView(state.inspectedParcel.latlng, 14, { animate: true });
        }
      });
    }

    // Sources Modal Triggers
    const btnOpenSources = document.getElementById('btn-open-sources');
    const modalSources = document.getElementById('modal-sources');
    const btnCloseSources = document.getElementById('btn-close-sources');
    const btnDismissSources = document.getElementById('btn-sources-dismiss');

    if (btnOpenSources && modalSources) {
      btnOpenSources.addEventListener('click', () => modalSources.classList.remove('hidden'));
    }
    if (btnCloseSources && modalSources) {
      btnCloseSources.addEventListener('click', () => modalSources.classList.add('hidden'));
    }
    if (btnDismissSources && modalSources) {
      btnDismissSources.addEventListener('click', () => modalSources.classList.add('hidden'));
    }

    // Detail Modal Triggers
    const modalDetail = document.getElementById('modal-detail');
    const btnCloseDetail = document.getElementById('btn-close-detail');
    const btnCloseDetailFooter = document.getElementById('btn-close-detail-footer');
    const btnFocusMap = document.getElementById('btn-focus-on-map');
    const btnRefreshInat = document.getElementById('btn-load-inat-local');

    if (btnCloseDetail && modalDetail) {
      btnCloseDetail.addEventListener('click', () => modalDetail.classList.add('hidden'));
    }
    if (btnCloseDetailFooter && modalDetail) {
      btnCloseDetailFooter.addEventListener('click', () => modalDetail.classList.add('hidden'));
    }

    if (btnFocusMap && modalDetail) {
      btnFocusMap.addEventListener('click', () => {
        modalDetail.classList.add('hidden');
        collapseSheetOnMobile();
        if (state.selectedLocation && map) {
          map.setView([state.selectedLocation.lat, state.selectedLocation.lng], 12, { animate: true });
          const marker = locationMarkers[state.selectedLocation.id];
          if (marker) {
            setTimeout(() => marker.openPopup(), 400);
          }
        } else if (state.selectedSpecies) {
          filterBySpecies(state.selectedSpecies.id);
        }
      });
    }

    if (btnRefreshInat) {
      btnRefreshInat.addEventListener('click', () => {
        if (state.selectedLocation) {
          loadLocalInatPhotos(state.selectedLocation.lat, state.selectedLocation.lng, state.selectedLocation.speciesIds);
        } else if (state.selectedSpecies) {
          loadSpeciesInatPhotos(state.selectedSpecies.inatTaxonId);
        }
      });
    }

    // Escape key modal & inspector dismissal
    window.addEventListener('keydown', e => {
      if (e.key === 'Escape') {
        const srcOpen = modalSources && !modalSources.classList.contains('hidden');
        const detOpen = modalDetail && !modalDetail.classList.contains('hidden');
        if (srcOpen || detOpen) {
          if (modalSources) modalSources.classList.add('hidden');
          if (modalDetail) modalDetail.classList.add('hidden');
        } else if (inspectorEl && !inspectorEl.classList.contains('hidden')) {
          inspectorEl.classList.add('hidden');
          state.inspectedParcel = null;
          if (highlightParcelLayer && map) {
            map.removeLayer(highlightParcelLayer);
            highlightParcelLayer = null;
          }
        }
      }
    });

    [modalSources, modalDetail].forEach(modal => {
      if (modal) {
        modal.addEventListener('click', e => {
          if (e.target === modal) modal.classList.add('hidden');
        });
      }
    });

    // Clickable months inside the 12-month phenology calendar
    const phenoCalEl = document.getElementById('detail-phenology-calendar');
    if (phenoCalEl) {
      phenoCalEl.addEventListener('click', e => {
        const col = e.target.closest('[data-month]');
        if (!col) return;
        const m = parseInt(col.getAttribute('data-month'), 10);
        if (m >= 1 && m <= 12) {
          jumpToPeriod(m, state.decade);
          if (state.selectedLocation) openLocationModal(state.selectedLocation.id);
          else if (state.selectedSpecies) openSpeciesModal(state.selectedSpecies.id);
        }
      });
    }

    // Sync initial tab state without expanding mobile sheet
    setActiveTab(state.activeTab, { keepSheet: true });
  }

  // =========================================================================
  // Expose Application Public Interface
  // =========================================================================
  window.florestasApp = {
    state,
    openLocationModal,
    openSpeciesModal,
    filterBySpecies,
    resetAllFilters,
    updateLanguage
  };

  // =========================================================================
  // Initialization Routine
  // =========================================================================
  function init() {
    const minHead = document.getElementById('minerals-sticky-head');
    if (minHead) minHead.classList.add('hidden');

    syncTimeControls();
    initMap();
    bindEvents();
    bindMineralsEvents();
    updateLanguage(state.lang);
    updateMineralsLanguage();
    syncFilterButtons();
    measureSheetPeek();
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    init();
  }
})();
