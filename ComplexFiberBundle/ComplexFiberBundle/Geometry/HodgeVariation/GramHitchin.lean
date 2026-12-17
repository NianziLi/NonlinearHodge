import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import ComplexFiberBundle.Geometry.HodgeVariation.GramChange
import ComplexFiberBundle.Geometry.HodgeVariation.GramStrict

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology InnerProductSpace ContDiff Matrix
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Matrix.Norms.Operator
variable {n : ℕ}
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ
local notation "⟪" a ", " b "⟫" => inner ℂ a b

/-- For a holomorphic subbundle invariant by a Higgs field, the mixed
derivative of the logarithmic determinant metric is nonnegative. Equality
forces both second fundamental forms to vanish. -/
theorem lap_logGram {s : ℂ → Fin n → E} {A B : ℂ → E →L[ℂ] E} {x : ℂ}
    (P Q : E →L[ℂ] E)
    (h : ∀ᶠ z in 𝓝 x, unitaryAt A z ∧ unitaryAt B z ∧ ∀ i,
      DifferentiableAt ℝ (fun y => s y i) z ∧ holAt A B (fun y => s y i) z)
    (hd : ∀ i, DifferentiableAt ℝ (nabla A 1 (fun y => s y i)) x)
    (hc : ∀ i, CurvatureAt A B P Q (fun y => s y i) x)
    (hadj : ∀ v w, ⟪P v,w⟫ = ⟪v,Q w⟫)
    (hp : ∀ i, P (s x i) ∈ Submodule.span ℂ (Set.range (s x)))
    (he : LinearIndependent ℂ (s x)) :
    let a := (lap (fun y => logGram (s y)) x).re
    let U := Submodule.span ℂ (Set.range (s x))
    0 ≤ a ∧ (a = 0 → ∀ i, nabla A 1 (fun y => s y i) x ∈ U ∧ Q (s x i) ∈ U) := by
  let d := fun z i => nabla A 1 (fun y => s y i) z
  let G := fun z => cross (s z) (s z)
  let H := fun z => cross (s z) (d z)
  have hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ G z := by
    filter_upwards [h] with z hz
    exact cross_differentiable (s:=s) (t:=s)
      (fun i => (hz.2.2 i).1) (fun i => (hz.2.2 i).1)
  have h10 : mat10 G =ᶠ[𝓝 x] H := by
    filter_upwards [h,hg] with z hz dz
    ext i j
    rw [entry10 dz]
    exact gram_d10 hz.1 hz.2.1 (hz.2.2 i).1 (hz.2.2 j).1 (hz.2.2 i).2 (hz.2.2 j).2
  obtain ⟨ha,hb,hs⟩ := h.self_of_nhds
  have h01 : mat01 G x = cross (d x) (s x) := by
    ext i j
    rw [entry01 hg.self_of_nhds]
    exact gram_delBar ha hb (hs i).1 (hs j).1 (hs i).2 (hs j).2
  have hh : DifferentiableAt ℝ H x :=
    cross_differentiable (s:=s) (t:=d) (fun i => (hs i).1) hd
  have hadj' (v w : E) : ⟪v,P w⟫ = ⟪Q v,w⟫ := by
    rw [← inner_conj_symm v,hadj,inner_conj_symm]
  have h11 : mat01 H x = cross (d x) (d x) +
      (cross (Q ∘ s x) (Q ∘ s x) - cross (P ∘ s x) (P ∘ s x)) := by
    ext i j
    rw [entry01 hh]
    have h' := gram_ricci ha hb (hs i).1 (hd j) (hs i).2
      (h.mono fun _ hz => (hz.2.2 j).2) (hc j)
    rw [inner_sub_right,hadj',← hadj (s x i)] at h'
    exact h'
  refine normalized_positivity (s x) (d x) he P Q hadj hp (lap (detLog G) x) ?_
  intro K hk
  have ha' := lap_normalized hg (fun z => cross_real (s z)) hh h10 K hk
  rw [h11,h01] at ha'
  exact ha'

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature