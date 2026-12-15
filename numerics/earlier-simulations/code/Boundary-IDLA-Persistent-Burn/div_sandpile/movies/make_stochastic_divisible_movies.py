#!/usr/bin/env python3
"""Render movies for a stochastic divisible sandpile.

Rule used in both dimensions:
  * parallel toppling;
  * an unstable site with mass m > 1 has excess e = m - 1;
  * it keeps mass 1;
  * e is split into K equal packets;
  * each packet independently chooses a nearest neighbor uniformly.

The expected update is the usual divisible sandpile update.
"""

from __future__ import annotations

import io
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from PIL import Image, ImageDraw


OUT_DIR = Path(__file__).resolve().parent
FPS = 5
N_FRAMES = 100
DURATION_MS = int(1000 / FPS)
SEED = 20260827


def save_gif(frames: list[Image.Image], path: Path) -> None:
    rgb_frames = [frame.convert("RGB") for frame in frames]
    rgb_frames[0].save(
        path,
        save_all=True,
        append_images=rgb_frames[1:],
        duration=DURATION_MS,
        loop=0,
        optimize=True,
        disposal=2,
    )


def fig_to_image(fig: plt.Figure) -> Image.Image:
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=120, facecolor=fig.get_facecolor())
    plt.close(fig)
    buf.seek(0)
    return Image.open(buf).convert("RGB")


def add_intro_frames(frames: list[Image.Image], title: str, dimension_text: str) -> None:
    fig = plt.figure(figsize=(8, 4.5), facecolor="#f7f6f0")
    ax = fig.add_axes([0, 0, 1, 1])
    ax.axis("off")
    ax.text(0.5, 0.84, title, ha="center", va="center", fontsize=24, weight="bold")
    ax.text(
        0.5,
        0.73,
        dimension_text,
        ha="center",
        va="center",
        fontsize=14,
        color="#303030",
    )
    rule = (
        "Parallel stochastic toppling rule\n\n"
        "1. Unstable means mass m > 1.\n"
        "2. The site keeps mass 1 and releases excess e = m - 1.\n"
        "3. Split e into equal packets.\n"
        "4. Each packet independently chooses a nearest neighbor uniformly.\n\n"
        "In expectation this is the ordinary divisible sandpile Laplacian."
    )
    ax.text(
        0.14,
        0.42,
        rule,
        ha="left",
        va="center",
        fontsize=13,
        linespacing=1.45,
        bbox=dict(facecolor="white", edgecolor="#d5d0c2", boxstyle="round,pad=0.6"),
    )
    intro = fig_to_image(fig)
    frames.extend([intro.copy() for _ in range(10)])


def choose_record_steps(max_steps: int, n_needed: int) -> np.ndarray:
    early = np.linspace(0, min(80, max_steps), 28)
    late = np.geomspace(max(81, max_steps // 24), max_steps, n_needed - len(early))
    steps = np.unique(np.rint(np.concatenate([early, late])).astype(int))
    if len(steps) < n_needed:
        extra = np.linspace(0, max_steps, n_needed)
        steps = np.unique(np.rint(np.concatenate([steps, extra])).astype(int))
    return steps[:n_needed]


def stochastic_step_1d(eta: np.ndarray, rng: np.random.Generator, packets: int) -> np.ndarray:
    n = len(eta)
    z = np.maximum(eta - 1.0, 0.0)
    z[0] = 0.0
    z[-1] = 0.0
    eta -= z
    amount = z / packets
    sites = np.arange(n)
    active = amount > 0
    for _ in range(packets):
        left = rng.random(n) < 0.5
        dest = sites + np.where(left, -1, 1)
        valid = active & (dest >= 0) & (dest < n)
        np.add.at(eta, dest[valid], amount[valid])
    eta[0] = 0.0
    eta[-1] = 0.0
    return z


def simulate_1d() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    rng = np.random.default_rng(SEED)
    n = 321
    center = n // 2
    eta = np.zeros(n, dtype=float)
    eta[center] = 96.0
    odometer = np.zeros(n, dtype=float)
    max_steps = 15000
    record_steps = choose_record_steps(max_steps, N_FRAMES - 10)
    mass_frames = []
    odo_frames = []
    actual_steps = []
    target_index = 0
    for step in range(max_steps + 1):
        if target_index < len(record_steps) and step == record_steps[target_index]:
            mass_frames.append(eta.copy())
            odo_frames.append(odometer.copy())
            actual_steps.append(step)
            target_index += 1
        if step == max_steps or eta.max() <= 1.0005:
            while len(mass_frames) < N_FRAMES - 10:
                mass_frames.append(eta.copy())
                odo_frames.append(odometer.copy())
                actual_steps.append(step)
            break
        z = stochastic_step_1d(eta, rng, packets=2)
        odometer += z
    return np.array(mass_frames), np.array(odo_frames), np.array(actual_steps)


def render_1d_movie() -> Path:
    mass_frames, odo_frames, steps = simulate_1d()
    frames: list[Image.Image] = []
    add_intro_frames(frames, "Stochastic Divisible Sandpile in 1D", "single source on an interval")

    x = np.arange(mass_frames.shape[1]) - mass_frames.shape[1] // 2
    max_odo = max(float(odo_frames.max()), 1.0)
    for eta, odo, step in zip(mass_frames, odo_frames, steps):
        fig = plt.figure(figsize=(8, 4.5), facecolor="#f7f6f0")
        gs = fig.add_gridspec(
            2,
            2,
            width_ratios=[3.3, 1.25],
            height_ratios=[1.0, 0.55],
            left=0.08,
            right=0.97,
            bottom=0.12,
            top=0.86,
            wspace=0.24,
            hspace=0.22,
        )
        ax = fig.add_subplot(gs[0, 0])
        ax2 = fig.add_subplot(gs[1, 0], sharex=ax)
        txt = fig.add_subplot(gs[:, 1])
        txt.axis("off")

        ax.fill_between(x, eta, color="#348ABD", alpha=0.82, linewidth=0)
        ax.plot(x, eta, color="#1f5f85", lw=1.6)
        ax.axhline(1.0, color="#C43C39", lw=1.4, ls="--")
        ax.set_ylim(0, 3.2)
        ax.set_xlim(-82, 82)
        ax.set_ylabel("mass")
        ax.set_title(
            f"1D stochastic divisible sandpile - step {step}",
            loc="left",
            fontsize=12,
            weight="bold",
        )
        ax.text(-80, 1.08, "capacity 1", color="#8b2523", fontsize=9)
        ax.grid(True, color="#dfddd5", lw=0.6)

        ax2.fill_between(x, odo / max_odo, color="#E24A33", alpha=0.78, linewidth=0)
        ax2.plot(x, odo / max_odo, color="#9a2e22", lw=1.1)
        ax2.set_ylim(0, 1.05)
        ax2.set_xlabel("site")
        ax2.set_ylabel("odometer\nscaled")
        ax2.grid(True, color="#dfddd5", lw=0.6)

        active = int(np.count_nonzero(eta > 1.0005))
        occupied = int(np.count_nonzero(eta > 1e-3))
        txt.text(
            0.0,
            0.96,
            "At each site with m > 1:\n"
            "e = m - 1, keep 1\n"
            "two packets of mass e/2\n"
            "each independently\n"
            "chooses left or right.",
            fontsize=10.2,
            linespacing=1.42,
            va="top",
        )
        txt.text(
            0.0,
            0.36,
            f"unstable sites: {active}\n"
            f"sites with mass: {occupied}\n"
            f"total mass: {eta.sum():.1f}",
            fontsize=11,
            linespacing=1.5,
            bbox=dict(facecolor="white", edgecolor="#d5d0c2", boxstyle="round,pad=0.45"),
        )
        frames.append(fig_to_image(fig))

    path = OUT_DIR / "stochastic_divisible_sandpile_1d.gif"
    save_gif(frames, path)
    return path


def stochastic_step_2d(eta: np.ndarray, rng: np.random.Generator, packets: int) -> np.ndarray:
    z = np.maximum(eta - 1.0, 0.0)
    z[0, :] = 0.0
    z[-1, :] = 0.0
    z[:, 0] = 0.0
    z[:, -1] = 0.0
    eta -= z
    amount = z / packets
    for _ in range(packets):
        dirs = rng.integers(0, 4, size=eta.shape)
        eta[:-1, :] += amount[1:, :] * (dirs[1:, :] == 0)
        eta[1:, :] += amount[:-1, :] * (dirs[:-1, :] == 1)
        eta[:, :-1] += amount[:, 1:] * (dirs[:, 1:] == 2)
        eta[:, 1:] += amount[:, :-1] * (dirs[:, :-1] == 3)
    eta[0, :] = 0.0
    eta[-1, :] = 0.0
    eta[:, 0] = 0.0
    eta[:, -1] = 0.0
    return z


def simulate_2d() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    rng = np.random.default_rng(SEED + 1)
    n = 141
    center = n // 2
    eta = np.zeros((n, n), dtype=float)
    eta[center, center] = 3200.0
    odometer = np.zeros_like(eta)
    max_steps = 7000
    record_steps = choose_record_steps(max_steps, N_FRAMES - 10)
    mass_frames = []
    odo_frames = []
    actual_steps = []
    target_index = 0
    for step in range(max_steps + 1):
        if target_index < len(record_steps) and step == record_steps[target_index]:
            mass_frames.append(eta.copy())
            odo_frames.append(odometer.copy())
            actual_steps.append(step)
            target_index += 1
        if step == max_steps or eta.max() <= 1.0005:
            while len(mass_frames) < N_FRAMES - 10:
                mass_frames.append(eta.copy())
                odo_frames.append(odometer.copy())
                actual_steps.append(step)
            break
        z = stochastic_step_2d(eta, rng, packets=4)
        odometer += z
    return np.array(mass_frames), np.array(odo_frames), np.array(actual_steps)


def render_2d_movie() -> Path:
    mass_frames, odo_frames, steps = simulate_2d()
    frames: list[Image.Image] = []
    add_intro_frames(frames, "Stochastic Divisible Sandpile in 2D", "single source on a square box")

    n = mass_frames.shape[1]
    extent = [-(n // 2), n // 2, -(n // 2), n // 2]
    max_odo = max(float(np.percentile(odo_frames, 99.7)), 1.0)
    for eta, odo, step in zip(mass_frames, odo_frames, steps):
        fig = plt.figure(figsize=(8, 4.5), facecolor="#f7f6f0")
        gs = fig.add_gridspec(
            1,
            3,
            width_ratios=[1.5, 1.5, 1.08],
            left=0.06,
            right=0.97,
            bottom=0.12,
            top=0.84,
            wspace=0.18,
        )
        ax = fig.add_subplot(gs[0, 0])
        ax2 = fig.add_subplot(gs[0, 1])
        txt = fig.add_subplot(gs[0, 2])
        txt.axis("off")

        im = ax.imshow(
            eta.T,
            origin="lower",
            extent=extent,
            cmap="viridis",
            vmin=0,
            vmax=1.35,
            interpolation="nearest",
        )
        ax.contour(
            eta.T > 1e-3,
            levels=[0.5],
            colors=["white"],
            linewidths=0.65,
            origin="lower",
            extent=extent,
        )
        ax.set_title("mass", fontsize=12)
        ax.set_xticks([])
        ax.set_yticks([])

        ax2.imshow(
            np.clip(odo.T / max_odo, 0, 1),
            origin="lower",
            extent=extent,
            cmap="magma",
            vmin=0,
            vmax=1,
            interpolation="nearest",
        )
        ax2.contour(
            odo.T > 1e-6,
            levels=[0.5],
            colors=["cyan"],
            linewidths=0.55,
            origin="lower",
            extent=extent,
        )
        ax2.set_title("odometer, scaled", fontsize=12)
        ax2.set_xticks([])
        ax2.set_yticks([])

        active = int(np.count_nonzero(eta > 1.0005))
        occupied = int(np.count_nonzero(eta > 1e-3))
        txt.text(
            0.0,
            0.96,
            "At each site with m > 1:\n"
            "e = m - 1, keep 1\n"
            "four packets of mass e/4\n"
            "each independently\n"
            "chooses N, S, E, or W.",
            fontsize=10.2,
            linespacing=1.35,
            va="top",
        )
        txt.text(
            0.0,
            0.32,
            f"step: {step}\n"
            f"unstable sites: {active}\n"
            f"sites with mass: {occupied}\n"
            f"total mass: {eta.sum():.1f}\n"
            "white/cyan outlines\n"
            "show the toppled region",
            fontsize=10.2,
            linespacing=1.38,
            bbox=dict(facecolor="white", edgecolor="#d5d0c2", boxstyle="round,pad=0.45"),
        )
        fig.text(
            0.06,
            0.91,
            f"2D stochastic divisible sandpile - step {step}",
            fontsize=15,
            weight="bold",
        )
        frames.append(fig_to_image(fig))

    path = OUT_DIR / "stochastic_divisible_sandpile_2d.gif"
    save_gif(frames, path)
    return path


def main() -> None:
    path_1d = render_1d_movie()
    path_2d = render_2d_movie()
    for path in [path_1d, path_2d]:
        print(f"wrote {path} ({path.stat().st_size / 1024 / 1024:.1f} MB)")


if __name__ == "__main__":
    main()
