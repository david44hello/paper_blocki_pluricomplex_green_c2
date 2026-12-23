# Cryptographic Timestamp Proof — paper_blocki_pluricomplex_green_c2 (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_blocki_pluricomplex_green_c2 (v5)`
- **Proof Package Generated:** `2026-12-23 13:50:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a258145f408feb01ceb365993f0e0df841e8cac068685f108820945482ce3476`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:50:19 UTC** (signed by DigiCert, serial `0x04B0A89876C8B240A456D1CF55AD6EAC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `blocki_pluricomplex_green_c2_v5.pdf` | 790,847 | `58613e65cebb6b66a4f8e05ec47a99532ebf178eb5cbe1b460f55984fddc7c1a` |
| `blocki_pluricomplex_green_c2_v5.tex` | 128,084 | `02da4e7e22223bfc84987cc5afd7b17ccbdfed5d4d671fc77c187778d46c26be` |
| `blocki_pluricomplex_green_c2_v5_source.zip` | 36,605 | `95d7e1726655ca0485740b6afd436cb8362d76b79e231083497d90688bab4c6a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a258145f408feb01ceb365993f0e0df841e8cac068685f108820945482ce3476`) at **`2026-12-23 13:50:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `blocki_pluricomplex_green_c2_v5.pdf.tsr` certifies `blocki_pluricomplex_green_c2_v5.pdf` (SHA-256 `58613e65cebb6b66a4f8e05ec47a99532ebf178eb5cbe1b460f55984fddc7c1a`) at **`2026-12-23 13:50:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a258145f408feb01ceb365993f0e0df841e8cac068685f108820945482ce3476`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `blocki_pluricomplex_green_c2_v5.pdf.ots` certifies `blocki_pluricomplex_green_c2_v5.pdf` (SHA-256 `58613e65cebb6b66a4f8e05ec47a99532ebf178eb5cbe1b460f55984fddc7c1a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567733
- **GitHub:** https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567733`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_blocki_pluricomplex_green_c2`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_blocki_pluricomplex_green_c2 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `blocki_pluricomplex_green_c2_v5.pdf` and `blocki_pluricomplex_green_c2_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
