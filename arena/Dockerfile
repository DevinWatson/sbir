# Multi-stage Linux container for leanprover/lean-kernel-arena
# Builds sbir-cli completely offline (zero external Cargo crates).

FROM rust:1.85-slim-bookworm AS builder

WORKDIR /src/checker
COPY checker/ /src/checker/

RUN cargo build --release -p sbir-cli --offline

FROM debian:bookworm-slim AS runtime

COPY --from=builder /src/checker/target/release/sbir-cli /usr/local/bin/sbir-cli

ENTRYPOINT ["/usr/local/bin/sbir-cli", "--arena"]
