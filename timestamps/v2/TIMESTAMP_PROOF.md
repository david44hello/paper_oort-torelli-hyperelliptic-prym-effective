# Cryptographic Timestamp Proof — paper_oort-torelli-hyperelliptic-prym-effective (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_oort-torelli-hyperelliptic-prym-effective (v2)`
- **Proof Package Generated:** `2026-12-23 17:02:43 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0eef45525e7598463a62be572aacb3bac15cd7b19c856a3dd25ddc6fef262557`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 17:02:41 UTC** (signed by DigiCert, serial `0xDFE021316289A1CA001E514959C9156E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `oort_torelli_hyperelliptic_prym_v2_frozen.pdf` | 1,041,991 | `7dd5f8f0020c02371661e12d12eacf4bc7145a4efccbb16b4d4cdf80b1e1a787` |
| `oort_torelli_hyperelliptic_prym_v2_source.zip` | 46,608 | `9d34d12d273487e808d67816394806260c0427d040372551600b607358cd61d3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0eef45525e7598463a62be572aacb3bac15cd7b19c856a3dd25ddc6fef262557`) at **`2026-12-23 17:02:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `oort_torelli_hyperelliptic_prym_v2_frozen.pdf.tsr` certifies `oort_torelli_hyperelliptic_prym_v2_frozen.pdf` (SHA-256 `7dd5f8f0020c02371661e12d12eacf4bc7145a4efccbb16b4d4cdf80b1e1a787`) at **`2026-12-23 17:02:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0eef45525e7598463a62be572aacb3bac15cd7b19c856a3dd25ddc6fef262557`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `oort_torelli_hyperelliptic_prym_v2_frozen.pdf.ots` certifies `oort_torelli_hyperelliptic_prym_v2_frozen.pdf` (SHA-256 `7dd5f8f0020c02371661e12d12eacf4bc7145a4efccbb16b4d4cdf80b1e1a787`) — **Pending Bitcoin confirmation — submitted 2026-12-23 17:02 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25574035
- **GitHub:** https://github.com/david44hello/paper_oort-torelli-hyperelliptic-prym-effective/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25574035`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_oort-torelli-hyperelliptic-prym-effective/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_oort-torelli-hyperelliptic-prym-effective`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `oort_torelli_hyperelliptic_prym_v2_frozen.pdf` and `oort_torelli_hyperelliptic_prym_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
