import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilDiscConnections
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilRealPeriods
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Real periods and the Hodge projection of a curve

On a cover with connected double intersections, real Čech cocycles are
given by numbers on edges. A holomorphic representative is a function
on each intersection. Values outside overlaps are immaterial because
the coboundary conditions test equality only on overlaps.

Real periods inject by the maximum principle. A dimension bound then
gives surjectivity, even with real constants as representatives.
-/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.CechHodge

local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι : Type*} [TopologicalSpace S] (O : ι → Opens S)

/-- Constant one-cocycles on the nerve. -/
def realCocycles : Submodule ℝ (ι → ι → ℝ) where
  carrier := {a | ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → a i j + a j k = a i k}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i j k s hi hj hk
    simp only [Pi.add_apply]
    rw [add_add_add_comm, ha i j k s hi hj hk, hb i j k s hi hj hk]
  smul_mem' := by
    intro c a ha i j k s hi hj hk
    simp only [Pi.smul_apply, ← smul_add, ha i j k s hi hj hk]

/-- The quotient also forgets all values on empty edges. -/
def realBoundaries : Submodule ℝ (realCocycles O) where
  carrier := {a | ∃ b : ι → ℝ, ∀ i j s, s ∈ O i → s ∈ O j → a.val i j = b j - b i}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x + y, fun i j s hi hj => ?_⟩
    change a.val i j + b.val i j = (x j + y j) - (x i + y i)
    rw [hx i j s hi hj, hy i j s hi hj, sub_add_sub_comm]
  smul_mem' := by
    rintro c a ⟨x,hx⟩
    refine ⟨c • x, fun i j s hi hj => ?_⟩
    change c • a.val i j = c • x j - c • x i
    rw [hx i j s hi hj, smul_sub]

abbrev realH1 := (realCocycles O) ⧸ realBoundaries O

variable [ChartedSpace ℂ S]

private theorem hol_add {U : Set S} (hU : IsOpen U) {f g : S → ℂ}
    (hf : MDifferentiableOn IC IC f U) (hg : MDifferentiableOn IC IC g U) :
    MDifferentiableOn IC IC (f + g) U := by
  intro s hs
  have hn := hU.mem_nhds hs
  exact ((hf.mdifferentiableAt hn).add (hg.mdifferentiableAt hn)).mdifferentiableWithinAt

private theorem hol_smul {U : Set S} (hU : IsOpen U) (c : ℝ) {f : S → ℂ}
    (hf : MDifferentiableOn IC IC f U) : MDifferentiableOn IC IC (c • f) U := by
  rw [show c • f = (c : ℂ) • f by funext s; exact Complex.real_smul]
  intro s hs
  exact ((hf.mdifferentiableAt (hU.mem_nhds hs)).const_smul c).mdifferentiableWithinAt

/-- Holomorphic one-cocycles as a real vector space. -/
def holomorphicCocycles : Submodule ℝ (ι → ι → S → ℂ) where
  carrier := {z | (∀ i j, MDifferentiableOn IC IC (z i j) (O i ∩ O j)) ∧
    ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → z i j s + z j k s = z i k s}
  zero_mem' := ⟨fun _ _ => mdifferentiableOn_const, by simp⟩
  add_mem' := by
    rintro z w ⟨hz,h⟩ ⟨hw,k⟩
    refine ⟨fun i j => hol_add ((O i).isOpen.inter (O j).isOpen) (hz i j) (hw i j), ?_⟩
    intro i j l s hi hj hl
    simp only [Pi.add_apply]
    rw [add_add_add_comm, h i j l s hi hj hl, k i j l s hi hj hl]
  smul_mem' := by
    rintro c z ⟨hz,h⟩
    refine ⟨fun i j => hol_smul ((O i).isOpen.inter (O j).isOpen) c (hz i j), ?_⟩
    intro i j k s hi hj hk
    simp only [Pi.smul_apply, ← smul_add, h i j k s hi hj hk]

def holomorphicBoundaries : Submodule ℝ (holomorphicCocycles O) where
  carrier := {z | ∃ F : ι → S → ℂ, (∀ i, MDifferentiableOn IC IC (F i) (O i)) ∧
    ∀ i j s, s ∈ O i → s ∈ O j → z.val i j s = F j s - F i s}
  zero_mem' := ⟨0, fun _ => mdifferentiableOn_const, by simp⟩
  add_mem' := by
    rintro z w ⟨F,hF,hz⟩ ⟨G,hG,hw⟩
    refine ⟨F + G, fun i => hol_add (O i).isOpen (hF i) (hG i), fun i j s hi hj => ?_⟩
    change z.val i j s + w.val i j s = (F j s + G j s) - (F i s + G i s)
    rw [hz i j s hi hj, hw i j s hi hj, sub_add_sub_comm]
  smul_mem' := by
    rintro c z ⟨F,hF,hz⟩
    refine ⟨c • F, fun i => hol_smul (O i).isOpen c (hF i), fun i j s hi hj => ?_⟩
    change c • z.val i j s = c • F j s - c • F i s
    rw [hz i j s hi hj, smul_sub]

abbrev holomorphicH1 := (holomorphicCocycles O) ⧸ holomorphicBoundaries O

/-- Regard real periods as constant holomorphic functions. -/
def includePeriods : realCocycles O →ₗ[ℝ] holomorphicCocycles O where
  toFun a := ⟨fun i j _ => (a.val i j : ℂ), fun _ _ => mdifferentiableOn_const, by
    intro i j k s hi hj hk
    dsimp only
    rw [← Complex.ofReal_add, a.property i j k s hi hj hk]⟩
  map_add' a b := by
    apply Subtype.ext
    funext i j _
    exact Complex.ofReal_add _ _
  map_smul' c a := by
    apply Subtype.ext
    funext i j _
    change ((c * a.val i j : ℝ) : ℂ) = c • (a.val i j : ℂ)
    rw [Complex.ofReal_mul, Complex.real_smul]

def periodMap : realH1 O →ₗ[ℝ] holomorphicH1 O :=
  (realBoundaries O).mapQ (holomorphicBoundaries O) (includePeriods O) (by
    rintro a ⟨b,hb⟩
    refine ⟨fun i _ => (b i : ℂ), fun _ => mdifferentiableOn_const, fun i j s hi hj => ?_⟩
    change (a.val i j : ℂ) = (b j : ℂ) - b i
    rw [hb i j s hi hj, Complex.ofReal_sub])

variable {O}

theorem periodMap_injective_of_exact
    (h : ∀ (a : ι → ι → ℝ) (F : ι → S → ℂ), (∀ i, MDifferentiableOn IC IC (F i) (O i)) →
      (∀ i j s, s ∈ O i → s ∈ O j → F j s - F i s = (a i j : ℂ)) →
      ∃ b : ι → ℝ, ∀ i j s, s ∈ O i → s ∈ O j → a i j = b j - b i) :
    Function.Injective (periodMap O) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (realBoundaries O) x
  rw [LinearMap.mem_ker, periodMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨F,hF,ha⟩ := hx
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact h a.val F hF (fun i j s hi hj => (ha i j s hi hj).symm)

theorem projection_of_surjective (surj : Function.Surjective (periodMap O)) :
    HodgeProjectionSurjective O := by
  intro z hz hc
  let Z : holomorphicCocycles O := ⟨z,hz,hc⟩
  obtain ⟨x,hx⟩ := surj (Submodule.Quotient.mk Z)
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (realBoundaries O) x
  rw [periodMap, Submodule.mapQ_apply] at hx
  obtain ⟨F,hF,h⟩ := (Submodule.Quotient.eq (holomorphicBoundaries O)).mp hx.symm
  refine ⟨F,fun i j => (a.val i j : ℂ),hF,fun i j s hi hj => ?_⟩
  exact sub_eq_iff_eq_add.mp (h i j s hi hj)

theorem periodMap_surjective_of_dim [FiniteDimensional ℝ (holomorphicH1 O)]
    (inj : Function.Injective (periodMap O))
    (dim : Module.finrank ℝ (holomorphicH1 O) ≤ Module.finrank ℝ (realH1 O)) :
    Function.Surjective (periodMap O) := by
  letI : FiniteDimensional ℝ (realH1 O) := FiniteDimensional.of_injective (periodMap O) inj
  have heq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) dim
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp inj

variable [CompactSpace S] [ConnectedSpace S] {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- The maximum principle proves injectivity without a dimension hypothesis. -/
theorem periodMap_injective (e : Remak.CurveFrames O J) (cover : ∀ s, ∃ i, s ∈ O i)
    (conn : ∀ i, IsPreconnected (O i : Set S)) :
    Function.Injective (periodMap O) :=
  periodMap_injective_of_exact (realPeriods_exact e cover conn)

/-- A finite-dimensional bound on the holomorphic cohomology of the
chosen cover suffices for the Hodge projection used in the Weil proof. -/
theorem hodgeProjectionSurjective [FiniteDimensional ℝ (holomorphicH1 O)]
    (e : Remak.CurveFrames O J) (cover : ∀ s, ∃ i, s ∈ O i)
    (conn : ∀ i, IsPreconnected (O i : Set S))
    (dim : Module.finrank ℝ (holomorphicH1 O) ≤ Module.finrank ℝ (realH1 O)) :
    HodgeProjectionSurjective O :=
  projection_of_surjective (periodMap_surjective_of_dim (periodMap_injective e cover conn) dim)

end NonlinearHodge.PaperGeometry.Weil.CechHodge
