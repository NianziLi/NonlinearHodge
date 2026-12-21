import NonlinearBKNMorphism.Analysis.ChernLu.SymmetricFactors
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Real irreducible subspaces and normalized symmetric factors

The isotropy orbits preserve the real inner product. An invariant real
subspace therefore has an invariant orthogonal complement. In finite
dimension this implies that the irreducible real subspaces span the
whole tangent space. If each such subspace is complex and has normalized
holomorphic curvature, these subspaces supply the standard factors.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.SymmetricCurvature

open Schwarz Complex
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : KahlerTensor V} (C : SymmetricCurvature T)

/-- Irreducibility for the connected real isotropy action. -/
def RealIrreducible (S : Submodule ℝ V) : Prop :=
  S ≠ ⊥ ∧ C.Invariant S ∧ ∀ F : Submodule ℝ V, F ≤ S →
    C.Invariant F → F ≠ ⊥ → F = S

variable {C} {S : Submodule ℝ V}

/-- Stability under the complex structure upgrades the real subspace
to a complex factor with the same underlying real tangent space. -/
theorem RealIrreducible.factor (hs : C.RealIrreducible S)
    (hI : ∀ x ∈ S, I • x ∈ S)
    (hH : (∃ x ∈ S, ‖x‖ = 1 ∧ C.H x = 1) ∧ ∀ x ∈ S, ‖x‖ = 1 → C.H x ≤ 1) :
    ∃ W : Submodule ℂ V, W.restrictScalars ℝ = S ∧ C.Factor W := by
  let W : Submodule ℂ V := {
    carrier := S
    zero_mem' := S.zero_mem
    add_mem' := fun hx hy => S.add_mem hx hy
    smul_mem' := by
      intro z x hx
      change z • x ∈ S
      rw [← z.re_add_im,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ (hI x hx)) }
  exact ⟨W,rfl,hs.2.1,hs.2.2,hH⟩

variable [FiniteDimensional ℂ V]

/-- Translate the second orbit in time so that it reaches the test
vector at time t. Its initial vector still lies in the subspace. -/
theorem Invariant.orthogonal (hs : C.Invariant S) : C.Invariant Sᗮ := by
  intro a b x hx t y hy
  have hg : C.Carried a b (fun s => C.orbit a b y (s-t)) :=
    fun s => HasDerivAt.comp_sub_const s t (C.carried_orbit a b y (s-t))
  have h := hg.const_inner (C.carried_orbit a b x) t
  rw [sub_self,C.orbit_zero,C.orbit_zero] at h
  have he : ⟪C.orbit a b y (0-t),x⟫_ℝ = 0 := hx _ (hs a b y hy (0-t))
  rw [real_inner_eq_re_inner ℂ] at he ⊢
  exact h.trans he

/-- A nonzero invariant subspace contains a minimal one, by choosing
the least real dimension among its nonzero invariant subspaces. -/
theorem Invariant.contains_irreducible (hs : C.Invariant S) (hne : S ≠ ⊥) :
    ∃ F : Submodule ℝ V, F ≤ S ∧ C.RealIrreducible F := by
  classical
  let P := fun n : ℕ => ∃ F : Submodule ℝ V, F ≤ S ∧ F ≠ ⊥ ∧
    C.Invariant F ∧ Module.finrank ℝ F = n
  have hex : ∃ n, P n := ⟨_,S,le_rfl,hne,hs,rfl⟩
  obtain ⟨F,hF,hF₀,hF',hmin⟩ := Nat.find_spec hex
  refine ⟨F,hF,hF₀,hF',?_⟩
  intro G hG hi hn
  apply Submodule.eq_of_le_of_finrank_le hG
  rw [hmin]
  exact Nat.find_min' hex ⟨G,hG.trans hF,hn,hi,rfl⟩

variable (C)

/-- The span of the real irreducible factors is all of V, including
when V is zero-dimensional. -/
theorem realIrreducible_span :
    Submodule.span ℝ {x : V | ∃ S : Submodule ℝ V, C.RealIrreducible S ∧ x ∈ S} = ⊤ := by
  let A := {x : V | ∃ S : Submodule ℝ V, C.RealIrreducible S ∧ x ∈ S}
  let W := Submodule.span ℝ A
  have hi : C.Invariant W := by
    intro a b x hx t
    let L := NormedSpace.exp (t • C.op a b)
    change L x ∈ Submodule.span ℝ A
    change x ∈ Submodule.span ℝ A at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨S,hS,hy⟩ := hy
      exact Submodule.subset_span ⟨S,hS,hS.2.1 a b y hy t⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
  change W = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  by_contra hn
  obtain ⟨F,hF,hirr⟩ := hi.orthogonal.contains_irreducible hn
  have hin : F ≤ W := fun x hx => Submodule.subset_span ⟨F,hirr,hx⟩
  exact hirr.1 (eq_bot_iff.mpr ((le_inf hin hF).trans_eq W.inf_orthogonal_eq_bot))

/-- Real irreducibility and the normalization on each real factor give
the spanning condition and normalization in the complex formulation. -/
theorem standard_of_irreducible (hn : C.Nonpositive)
    (hI : ∀ S, C.RealIrreducible S → ∀ x ∈ S, I • x ∈ S)
    (hH : ∀ S, C.RealIrreducible S →
      (∃ x ∈ S, ‖x‖ = 1 ∧ C.H x = 1) ∧ ∀ x ∈ S, ‖x‖ = 1 → C.H x ≤ 1) :
    C.Standard := by
  refine ⟨hn,top_unique ?_⟩
  rw [← C.realIrreducible_span]
  apply Submodule.span_mono
  rintro x ⟨S,hs,hx⟩
  obtain ⟨W,hW,hf⟩ := hs.factor (hI S hs) (hH S hs)
  rw [← hW] at hx
  exact ⟨W,hf,hx⟩

end NonlinearBKNMorphism.ChernLu.Normal.SymmetricCurvature
