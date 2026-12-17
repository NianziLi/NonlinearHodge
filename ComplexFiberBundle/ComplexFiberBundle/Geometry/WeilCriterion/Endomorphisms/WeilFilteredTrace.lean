import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak
import Mathlib.LinearAlgebra.Trace

/-! # Nilpotent endomorphisms in the trace pairing

An adapted frame identifies the filtration with fixed subspaces.
A holomorphic transition preserving a subspace also preserves it after
differentiation. Composing its logarithmic derivative with a strictly
lowering endomorphism thus gives a nilpotent operator.
-/

noncomputable section

open Filter TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak.Bundle

variable {S ι V : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- An exhaustive finite filtration in adapted holomorphic frames.
The sequence may be extended by the entire fiber above its last step. -/
structure Filtration (A : Bundle O V) where
  step : ℕ → Submodule ℂ V
  zero : step 0 = ⊥
  increasing : Monotone step
  exhaustive : ∃ n, step n = ⊤
  preserves : ∀ i j s, s ∈ O i → s ∈ O j → ∀ n w, w ∈ step n → A.T i j s w ∈ step n

namespace Filtration

variable {A : Bundle O V} (F : Filtration A)

/-- Strict lowering in every positive step. -/
def Lowers (N : V →L[ℂ] V) : Prop :=
  ∀ n w, w ∈ F.step (n + 1) → N w ∈ F.step n

theorem nilpotent_of_lowers (N : V →L[ℂ] V) (hN : F.Lowers N) :
    IsNilpotent N.toLinearMap := by
  have kills (n : ℕ) : ∀ w ∈ F.step n, (N.toLinearMap ^ n) w = 0 := by
    induction n with
    | zero =>
      intro w hw
      rw [F.zero, Submodule.mem_bot] at hw
      rw [hw, map_zero]
    | succ n ih =>
      intro w hw
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (hN n w hw)
  obtain ⟨n,hn⟩ := F.exhaustive
  exact ⟨n, LinearMap.ext (fun w => kills n w (by rw [hn]; exact Submodule.mem_top))⟩

theorem trace_of_lowers (N : V →L[ℂ] V) (hN : F.Lowers N) :
    LinearMap.trace ℂ V N.toLinearMap = 0 :=
  isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
    (F.nilpotent_of_lowers N hN))

variable [FiniteDimensional ℂ V] (e : CurveFrames O J)

/-- Differentiate the vanishing of the component in a complement. -/
theorem derivative_preserves (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j)
    (v : ℂ) (n : ℕ) (w : V) (hw : w ∈ F.step n) :
    e.D i (A.T i j) s v w ∈ F.step n := by
  obtain ⟨U,hU⟩ := exists_isCompl (F.step n)
  let proj := (U.projectionOnto (F.step n) hU.symm).toContinuousLinearMap
  let P := proj.comp (ContinuousLinearMap.apply ℂ V w)
  let t := A.T i j ∘ (e.chart i).symm
  have hn := ((O i).isOpen.inter (O j).isOpen).mem_nhds (show s ∈ (O i ∩ O j : Set S)
    from ⟨hi,hj⟩)
  have ht : DifferentiableAt ℂ t (e.chart i s) :=
    e.in_chart hi ((A.hol i j).mdifferentiableAt hn)
  have hcont := (e.chart i).continuousOn_symm.continuousAt
    ((e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi)))
  have hnear : P ∘ t =ᶠ[𝓝 (e.chart i s)] fun _ => 0 := by
    have hn' : (O i ∩ O j : Set S) ∈ 𝓝 ((e.chart i).symm (e.chart i s)) := by
      rwa [(e.chart i).left_inv (e.mem hi)]
    filter_upwards [hcont hn'] with z hz
    exact (Submodule.projectionOnto_apply_eq_zero_iff hU.symm).mpr
      (F.preserves i j _ hz.1 hz.2 n w hw)
  have hd := hnear.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ P.differentiableAt ht, P.fderiv, fderiv_const_apply] at hd
  exact (Submodule.projectionOnto_apply_eq_zero_iff hU.symm).mp (DFunLike.congr_fun hd v)

theorem logDerivative_preserves (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j)
    (v : ℂ) (n : ℕ) (w : V) (hw : w ∈ F.step n) :
    ((e.D i (A.T i j) s v).comp (A.T j i s)) w ∈ F.step n :=
  F.derivative_preserves e i j s hi hj v n _ (F.preserves j i s hj hi n w hw)

/-- The trace pairing of a strictly lowering operator with the
logarithmic derivative vanishes pointwise on this overlap. -/
theorem trace_logDerivative (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j)
    (v : ℂ) (N : V →L[ℂ] V) (hN : F.Lowers N) :
    LinearMap.trace ℂ V ((N.comp ((e.D i (A.T i j) s v).comp (A.T j i s))).toLinearMap) = 0 :=
  F.trace_of_lowers _ fun n w hw =>
    hN n _ (F.logDerivative_preserves e i j s hi hj v (n+1) w hw)

end Filtration
end NonlinearHodge.PaperGeometry.Weil.Remak.Bundle
