// Snapshot of mainland Portugal DGT COS 2025v1 forest cover at zoom-8 resolution
// for instant low-zoom rendering (zoom <= 8, unfiltered "all forests" view).
// Filtered views, zoom >= 9, and click-to-inspect GetFeatureInfo continue to query
// live DGT GeoServer WMS directly.
//
//   node scripts/fetch-cos-overview.mjs
//
// Source: DGT (Direção-Geral do Território) — COS-S2:cos2025v1-s2.

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const OUT = path.join(ROOT, 'cos-overview.png');

const WMS_URL = 'https://geo2.dgterritorio.gov.pt/geoserver/ows';
const LAYER = 'COS-S2:cos2025v1-s2';
const CQL_FILTER = "cos25v1_n1_c = '5' OR cos25v1_n1_c = '4' OR cos25v1_n4_c = '2.2.2.1'";

// Matches DGT COS-S2:cos2025v1-s2 EX_GeographicBoundingBox (mainland Portugal)
const BOUNDS = { south: 36.70, west: -9.90, north: 42.20, east: -6.15 };

// Exact Spherical Mercator (EPSG:3857)
const R = 6378137;
const projX = lng => (R * lng * Math.PI) / 180;
const projY = lat => R * Math.log(Math.tan(Math.PI / 4 + ((lat * Math.PI) / 180) / 2));

const minx = projX(BOUNDS.west);
const maxx = projX(BOUNDS.east);
const miny = projY(BOUNDS.south);
const maxy = projY(BOUNDS.north);

// Zoom-8 resolution (156543.03392 m/px at z=0 divided by 2^8)
const RES_Z8 = 156543.03392 / 256;
const width = Math.round((maxx - minx) / RES_Z8);
const height = Math.round((maxy - miny) / RES_Z8);

const PNG_SIGNATURE = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]);
const sleep = ms => new Promise(r => setTimeout(r, ms));

async function fetchOverview(attempts = 3) {
  const params = new URLSearchParams({
    service: 'WMS',
    request: 'GetMap',
    layers: LAYER,
    styles: '',
    format: 'image/png8',
    transparent: 'true',
    version: '1.1.1',
    srs: 'EPSG:3857',
    width: String(width),
    height: String(height),
    bbox: `${minx},${miny},${maxx},${maxy}`,
    CQL_FILTER
  });
  const url = `${WMS_URL}?${params.toString()}`;

  console.log(`Fetching DGT COS overview (${width}x${height}, PNG8)...`);
  console.log(`Bounds (EPSG:4326): south=${BOUNDS.south}, west=${BOUNDS.west}, north=${BOUNDS.north}, east=${BOUNDS.east}`);

  let wait = 4000;
  for (let i = 1; i <= attempts; i++) {
    const t0 = Date.now();
    try {
      const res = await fetch(url, { signal: AbortSignal.timeout(120000) });
      if (!res.ok) {
        throw new Error(`HTTP ${res.status} ${res.statusText}`);
      }
      const contentType = res.headers.get('content-type') || '';
      if (!contentType.includes('image/png')) {
        const preview = (await res.text()).slice(0, 200);
        throw new Error(`Unexpected content-type "${contentType}": ${preview}`);
      }
      const buf = Buffer.from(await res.arrayBuffer());
      if (buf.length < 8 || !buf.subarray(0, 8).equals(PNG_SIGNATURE)) {
        throw new Error(`Invalid PNG signature (received ${buf.length} bytes)`);
      }
      fs.writeFileSync(OUT, buf);
      console.log(`Saved ${OUT} (${buf.length} bytes, ${Math.round(buf.length / 1024)} KB) in ${Date.now() - t0} ms.`);
      return;
    } catch (err) {
      console.warn(`  attempt ${i}/${attempts} failed: ${err.message}`);
      if (i === attempts) throw err;
      await sleep(wait);
      wait *= 2;
    }
  }
}

fetchOverview().catch(err => {
  console.error('Failed to fetch COS overview:', err);
  process.exit(1);
});
