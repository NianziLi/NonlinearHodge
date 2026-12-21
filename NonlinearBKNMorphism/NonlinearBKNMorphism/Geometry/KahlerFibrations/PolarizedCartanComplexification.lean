import NonlinearBKNMorphism.Algebra.LieAlgebras.ReductiveComplexGroup
import NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank
import Mathlib.LinearAlgebra.Projection
import Batteries.Tactic.OpenPrivate

/-!
# Universal complexification from the Cartan homeomorphism

Contract the imaginary factor while keeping the compact factor fixed.
The resulting based homotopy carries each loop to a loop in the given
compact subgroup, allowing the real-form extension theorem to be applied
to that very subgroup and its actual inclusion.
-/

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.Reductive
open ComplexFiberBundle.Algebra.LieGroups.CentralCover
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open private extensionOnProduct from NonlinearBKNMorphism.Algebra.LieAlgebras.ReductiveComplexGroup

variable {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]

/-- In the given polar coordinates the subgroup is exactly the zero
section. The contraction is relative to that section. -/
theorem polarizedCartanRetraction (c : ExpChart G.carrier G.model) (K : Subgroup G.carrier)
    (hK : IsCompact (K : Set G.carrier)) (hC : IsHomeomorph (cartan c K hK)) :
    ∃ (r : G.carrier → K) (H : G.carrier × unitInterval → G.carrier),
      Continuous r ∧ (∀ a : K, r a = a) ∧ Continuous H ∧
      (∀ g, H (g,0) = g) ∧ (∀ g, H (g,1) = (r g : G.carrier)) ∧
      ∀ a : K, ∀ t, H (a,t) = (a : G.carrier) := by
  let D := compactLie c K hK
  let e : (D × K) ≃ₜ G.carrier := hC.homeomorph _
  have zero (a : K) : e (0,a) = a := by
    change c.exp (Complex.I • (0 : G.model)) * (a : G.carrier) = _
    rw [smul_zero,c.exp_zero,one_mul]
  have fixed (a : K) : e.symm a = (0,a) := e.symm_apply_eq.mpr (zero a).symm
  let r := fun x : G.carrier => (e.symm x).2
  let H := fun p : G.carrier × unitInterval =>
    e (((1 : ℝ) - p.2.val) • (e.symm p.1).1, (e.symm p.1).2)
  refine ⟨r,H,e.symm.continuous.snd,?_,?_,?_,?_,?_⟩
  · intro a
    exact congrArg Prod.snd (fixed a)
  · have u : Continuous (fun p : G.carrier × unitInterval => e.symm p.1) :=
      e.symm.continuous.comp continuous_fst
    have t : Continuous (fun p : G.carrier × unitInterval => (1 : ℝ) - p.2.val) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    exact e.continuous.comp ((t.smul u.fst).prodMk u.snd)
  · intro g
    simp only [H,show (0 : unitInterval).val = 0 from rfl,sub_zero,one_smul,Prod.mk.eta,e.apply_symm_apply]
  · intro g
    simp only [H,show (1 : unitInterval).val = 1 from rfl,sub_self,zero_smul,zero,r]
  · intro a t
    simp only [H,fixed,smul_zero,zero]

private theorem retractLoops {P : Type*} [Group P] [TopologicalSpace P] [ConnectedSpace P]
    (K : Subgroup P) (r : P → K) (H : P × unitInterval → P)
    (hr : Continuous r) (hfix : ∀ a : K, r a = a) (hc : Continuous H)
    (h0 : ∀ g, H (g,0) = g) (h1 : ∀ g, H (g,1) = (r g : P))
    (hk : ∀ a : K, ∀ t, H (a,t) = (a : P)) : OntoFundamentalGroup K := by
  intro l hl l0 l1 _
  have r1 : r 1 = 1 := hfix 1
  have fix : ∀ t, H (1,t) = 1 := hk 1
  refine ⟨r ∘ l,hr.comp hl,by rw [Function.comp_apply,l0,r1],
    by rw [Function.comp_apply,l1,r1],fun p => H (l p.2,p.1),
    hc.comp ((hl.comp continuous_snd).prodMk continuous_fst),?_,fun t => h0 _,
    fun t => h1 _,?_,?_⟩
  · intro z
    exact isPreconnected_univ.subset_connectedComponent (mem_univ _) (mem_univ _)
  · intro t
    simp only [l0,fix]
  · intro t
    simp only [l1,fix]

private theorem imaginary_split {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (D : Submodule ℝ E) (hD : IsCompl D (imaginary D)) :
    Function.Bijective (fun z : D × D => (z.1 : E) + Complex.I • (z.2 : E)) := by
  let j := fun v : D => (⟨Complex.I • (v : E),v.val,v.property,rfl⟩ : imaginary D)
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      have h' : Complex.I • (x : E) = Complex.I • (y : E) := congrArg Subtype.val h
      exact Subtype.ext (smul_right_injective E Complex.I_ne_zero h')
    · rintro ⟨v,w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,rfl⟩
  let e := Equiv.prodCongr (Equiv.refl D) (Equiv.ofBijective j hj)
  exact (Submodule.prodEquivOfIsCompl D (imaginary D) hD).bijective.comp e.bijective

variable [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (c : ExpChart G.carrier G.model) (K : Subgroup G.carrier)
    (hK : IsCompact (K : Set G.carrier))

local notation "D" => compactLie c K hK

/-- Universal property for the actual inclusion of the compact subgroup,
with no restriction on the complex test Lie group beyond the definition. -/
theorem polarizedCartanExtension (hC : IsHomeomorph (cartan c K hK))
    (hD : IsCompl D (imaginary D)) [ChartedSpace D K] [LieGroup 𝓘(ℝ,D) ∞ K]
    (hi : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hd : ∀ v : D, differential D G.model K.subtype v = (v : G.model)) :
    ComplexificationMap D K G K.subtype := by
  obtain ⟨r,H,hr,hfix,hH,h0,h1,hk⟩ := polarizedCartanRetraction c K hK hC
  have loops := retractLoops K r H hr hfix hH h0 h1 hk
  have surj : Function.Surjective r := fun a => ⟨a,hfix a⟩
  have : ConnectedSpace K := surj.connectedSpace hr
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have split : Function.Bijective (fun z : D × D =>
      differential D G.model K.subtype z.1 + Complex.I • differential D G.model K.subtype z.2) := by
    simp only [hd]
    exact imaginary_split D hD
  refine ⟨hi,?_⟩
  intro R T nr sr fr gt tt st sc ch changes mulT invT k hsm
  let a := fun y : T => chartAt R y
  have ma : ∀ y, y ∈ (a y).source := fun y => mem_chart_source R y
  have hMul := fun x => contMDiffAt_iff.mp (mulT x)
  have hInv := fun x => contMDiffAt_iff.mp (invT x)
  have hsm' := fun x => contMDiffAt_iff.mp (hsm x)
  have : IsTopologicalGroup T := { continuous_mul := mulT.continuous, continuous_inv := invT.continuous }
  let _ : ChartedSpace R T := selectedCharts R a ma
  let _ : IsManifold 𝓘(ℂ,R) ⊤ T := selectedManifold a ma changes
  let _ : LieGroup 𝓘(ℂ,R) ⊤ T := {
    contMDiff_mul := by intro x; apply contMDiffAt_iff.mpr; exact hMul x
    contMDiff_inv := by intro x; apply contMDiffAt_iff.mpr; exact hInv x }
  have hsmT : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ k := by
    intro x
    apply contMDiffAt_iff.mpr
    exact hsm' x
  obtain ⟨f,⟨hf,ef⟩,hu⟩ := extensionOnProduct K hi split loops R T k hsmT
  have hf' := fun x => contMDiffAt_iff.mp (hf x)
  let _ : ChartedSpace R T := ch
  refine ⟨f,⟨?_,ef⟩,?_⟩
  · intro x
    apply contMDiffAt_iff.mpr
    exact hf' x
  · rintro g ⟨hg,eg⟩
    have hg' := fun x => contMDiffAt_iff.mp (hg x)
    let _ : ChartedSpace R T := selectedCharts R a ma
    exact hu g ⟨fun x => contMDiffAt_iff.mpr (hg' x),eg⟩

/-- The Cartan factorization gives the genuine universal complexification
of the real Lie group carried by the compact factor. -/
theorem polarizedCartanComplexification (hC : IsHomeomorph (cartan c K hK))
    (hD : IsCompl D (imaginary D)) [ChartedSpace D K] [LieGroup 𝓘(ℝ,D) ∞ K]
    (hi : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,G.model) ∞ K.subtype)
    (hd : ∀ v : D, differential D G.model K.subtype v = (v : G.model)) :
    Reductive.CompactComplexification G := by
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ⟨D,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    K.subtype,polarizedCartanExtension c K hK hC hD hi hd⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
