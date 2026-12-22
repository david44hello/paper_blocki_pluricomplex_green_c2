# Cryptographic Timestamp Proof — paper_blocki_pluricomplex_green_c2 (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_blocki_pluricomplex_green_c2 (v4)`
- **Proof Package Generated:** `2026-12-22 14:46:00 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9fbbd3b77507866b8759af91e9c61f7c08c700639dab8c4cda6b71b761b694ec`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 14:45:54 UTC** (signed by DigiCert, serial `0x81C7A95EA2FA7DFDD47A7DFE3EA690B8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 14:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Blocki_pluricomplex_Green_function_interior_C2_v4.pdf` | 790,967 | `b1c4218147337ee18c709798b981f14aefab2065e5c5d3bd42a0dbaa656b8fc7` |
| `blocki_pluricomplex_green_c2_v4.tex` | 128,049 | `ca3a5cf5e3aa1de62e477a1f932324d8896ef46e5e90803b6ef4fda0660b9299` |
| `blocki_pluricomplex_green_c2_v4_source.zip` | 36,681 | `9e4338457a5243144e5649a713dba75b8948cb2ef46c94b0ca8be1c87c7a029b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9fbbd3b77507866b8759af91e9c61f7c08c700639dab8c4cda6b71b761b694ec`) at **`2026-12-22 14:45:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Blocki_pluricomplex_Green_function_interior_C2_v4.pdf.tsr` certifies `Goel_Blocki_pluricomplex_Green_function_interior_C2_v4.pdf` (SHA-256 `b1c4218147337ee18c709798b981f14aefab2065e5c5d3bd42a0dbaa656b8fc7`) at **`2026-12-22 14:45:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9fbbd3b77507866b8759af91e9c61f7c08c700639dab8c4cda6b71b761b694ec`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Blocki_pluricomplex_Green_function_interior_C2_v4.pdf.ots` certifies `Goel_Blocki_pluricomplex_Green_function_interior_C2_v4.pdf` (SHA-256 `b1c4218147337ee18c709798b981f14aefab2065e5c5d3bd42a0dbaa656b8fc7`) — **Pending Bitcoin confirmation — submitted 2026-12-22 14:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25528595
- **GitHub:** https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25528595`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_blocki_pluricomplex_green_c2/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_blocki_pluricomplex_green_c2`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_blocki_pluricomplex_green_c2 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Blocki_pluricomplex_Green_function_interior_C2_v4.pdf` and `Goel_Blocki_pluricomplex_Green_function_interior_C2_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
