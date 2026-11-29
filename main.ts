import { readFileSync } from 'node:fs';
import { brotliDecompressSync } from 'node:zlib';

const code = brotliDecompressSync(readFileSync(new URL('solver.br', import.meta.url)));
await import('data:text/javascript;base64,' + code.toString('base64'));
