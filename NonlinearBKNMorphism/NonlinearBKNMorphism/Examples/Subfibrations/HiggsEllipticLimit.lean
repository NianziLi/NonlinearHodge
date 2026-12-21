import NonlinearBKNMorphism.Examples.Subfibrations.HiggsBootstrap

/-!
# Smooth limit of the scalar iteration in Example 4.22

The argument is local on the curve. Smoothness of the nonlinear right hand
side gives convergence of the Laplacians to every order by induction, with
one gain in differentiability at each step.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian Metric
open scoped ContDiff Topology Uniformity

namespace Planar


variable {U : Set ℂ} {u : ℕ → ℂ → ℝ} {f : ℂ → ℝ} {F : ℂ × ℝ × ℝ → ℝ}

theorem iteration_laplacian {k : ℕ} (hU : IsOpen U) (h : Converges U k u f)
    (hF : ∀ z, z.1 ∈ U → ContDiffAt ℝ ∞ F z)
    (he : ∀ n z, z ∈ U → Δ (u (n+1)) z = F (z, u (n+1) z, u n z)) :
    Converges U k (fun n => Δ (u (n+1))) (fun z => F (z,f z,f z)) := by
  have h₁ := h.reindex (tendsto_add_atTop_nat 1)
  have h₂ : Converges U k (fun _ z => z) (fun z => z) :=
    Converges.constant (fun _ _ => contDiffAt_id) k
  have h₃ := (h₂.pair (h₁.pair h hU) hU).comp hU (F := F)
    (fun _ _ hz => hF _ hz) (fun _ hz => hF _ hz)
  exact h₃.congr hU (fun n z hz => (he n z hz).symm) (fun _ _ => rfl)

theorem iteration_convergence (hU : IsOpen U) (h : Converges U 0 u f)
    (hF : ∀ z, z.1 ∈ U → ContDiffAt ℝ ∞ F z)
    (he : ∀ n z, z ∈ U → Δ (u (n+1)) z = F (z, u (n+1) z, u n z)) (k : ℕ) :
    Converges U k u f := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hd := iteration_laplacian hU ih hF he
    exact ((h.reindex (tendsto_add_atTop_nat 1)).upgrade hU hd).unshift h.smooth

end Planar

open Planar

/-- A locally uniform limit of smooth iterates of the scalar semilinear
equation is smooth and solves its diagonal equation. -/
theorem elliptic_limit_local {U : Set ℂ} (hU : IsOpen U)
    (u : ℕ → ℂ → ℝ) (f : ℂ → ℝ) (F : ℂ × ℝ × ℝ → ℝ)
    (hu : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (u n) z)
    (hF : ∀ z, z.1 ∈ U → ContDiffAt ℝ ∞ F z)
    (hl : TendstoLocallyUniformlyOn u f atTop U)
    (he : ∀ n z, z ∈ U → Δ (u (n+1)) z = F (z, u (n+1) z, u n z)) :
    ∀ z, z ∈ U → ContDiffAt ℝ ∞ f z ∧ Δ f z = F (z, f z, f z) := by
  have h : Converges U 0 u f := ⟨hu,hl⟩
  have hk := iteration_convergence hU h hF he
  intro z hz
  refine ⟨contDiffAt_infty.mpr (fun k => (hk k).regular hU z hz),?_⟩
  have hd := ((hk 2).reindex (tendsto_add_atTop_nat 1)).laplacian_tendsto hU hz
  exact tendsto_nhds_unique hd ((iteration_laplacian hU h hF he).localUniform.tendsto_at hz)

/-- Version for the uniformly convergent global iteration restricted to a base chart. -/
theorem elliptic_limit {U : Set ℂ} (hU : IsOpen U)
    (u : ℕ → ℂ → ℝ) (f : ℂ → ℝ) (F : ℂ × ℝ × ℝ → ℝ)
    (hu : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (u n) z)
    (hF : ∀ z, z.1 ∈ U → ContDiffAt ℝ ∞ F z)
    (hl : TendstoUniformlyOn u f atTop U)
    (he : ∀ n z, z ∈ U → Δ (u (n+1)) z = F (z, u (n+1) z, u n z)) :
    ∀ z, z ∈ U → ContDiffAt ℝ ∞ f z ∧ Δ f z = F (z, f z, f z) :=
  elliptic_limit_local hU u f F hu hF hl.tendstoLocallyUniformlyOn he

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

