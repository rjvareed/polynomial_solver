# Quintic Solver web application.
#   docker build -t quintic-solver .        (or: podman build -t quintic-solver .)
#   docker run --rm -p 8000:8000 quintic-solver

# ---- stage 1: fetch KaTeX so the app serves its own copy (no CDN needed at run time)
FROM docker.io/library/python:3.13-slim AS katex
ARG KATEX_VERSION=0.16.11
ARG KATEX_SHA256=8c5494c5f7d8e8bf73ff3fe64d4bd09a340e4878b7eec9bbd9ef8d8f3e24193f
ADD https://registry.npmjs.org/katex/-/katex-${KATEX_VERSION}.tgz /tmp/katex.tgz
RUN echo "${KATEX_SHA256}  /tmp/katex.tgz" | sha256sum -c - \
 && tar -xzf /tmp/katex.tgz -C /tmp \
 && mkdir -p /katex \
 && cp /tmp/package/dist/katex.min.js /tmp/package/dist/katex.min.css /katex/ \
 && cp -r /tmp/package/dist/fonts /katex/fonts

# ---- stage 2: the application
FROM docker.io/library/python:3.13-slim
ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1 \
    PORT=8000 \
    WEB_CONCURRENCY=3 \
    QUINTIC_SOLVE_TIMEOUT=20 \
    QUINTIC_PROVE_TIMEOUT=90
WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

COPY quintic.py sextic.py septic.py octic.py octic_groups.py nonic.py nonic_groups.py decic.py decic_groups.py general.py lowdegree.py proof.py formats.py app.py ./
COPY data ./data
COPY static ./static
COPY --from=katex /katex ./static/vendor/katex

RUN useradd --uid 10001 --no-create-home --shell /usr/sbin/nologin app
USER app

EXPOSE 8000
HEALTHCHECK --interval=30s --timeout=5s --start-period=10s --retries=3 \
  CMD python -c "import os, urllib.request; urllib.request.urlopen('http://127.0.0.1:%s/healthz' % os.environ.get('PORT', '8000'), timeout=3)"

# Sync workers: each request forks a short-lived child for the computation, which
# must not happen from a multi-threaded process. The gunicorn timeout sits above
# QUINTIC_PROVE_TIMEOUT so the app, not gunicorn, ends long computations.
CMD ["sh", "-c", "exec gunicorn --bind 0.0.0.0:${PORT} --workers ${WEB_CONCURRENCY} --preload --timeout 150 --worker-tmp-dir /dev/shm --access-logfile - app:app"]
