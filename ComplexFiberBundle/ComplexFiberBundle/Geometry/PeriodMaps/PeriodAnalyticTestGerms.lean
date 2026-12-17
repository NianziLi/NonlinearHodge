import Mathlib.GroupTheory.QuotientGroup.Defs
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodGermPullback
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodGermFrameChange

noncomputable section
open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] (g : T → S) (t : T)

variable (i : I) (hi : g t ∈ (V.ch i).base.source) (hc : ContinuousAt g t)
  (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) u)

/-- Project a constant integral vector in a flat local marking to a moving
holomorphic germ in the B frame. -/
def germPeriods (hi : g t ∈ (V.ch i).base.source) (hc : ContinuousAt g t)
    (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) u) :
    ZVec k →+ ↥(vectorGerms t (D k)) where
  toFun n := ⟨Germ.ofFun (fun u =>
      ((V.ch i).loc ((V.ch i).base (g u))).p (integerIn k n)), by
    refine ⟨_,rfl,?_⟩
    filter_upwards [hg,hc.eventually_mem ((V.ch i).base.open_source.mem_nhds hi)] with u hu hs
    have hp := ((V.ch i).phol _ ((V.ch i).base.map_source hs)).comp u hu
    exact hp.clm_apply (differentiableAt_const _)⟩
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun u => by simp only [map_zero]
  map_add' a b := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun u => by simp only [map_add]

theorem germPeriods_injective : Function.Injective (V.germPeriods g t i hi hc hg) := by
  intro m n h
  let a := (V.ch i).loc ((V.ch i).base (g t))
  have he : a.realMap (integerReal k m) = a.realMap (integerReal k n) :=
    (Germ.coe_eq.mp (congrArg Subtype.val h)).self_of_nhds
  have hr := a.realMap_bijective.1 he
  funext j
  exact Int.cast_injective (α := ℝ) (congrFun hr j)

/-- The exact quotient in the fixed frame uses the image of the integral
lattice, with no additional period relations. -/
theorem projectGerm_eq_mk (a b : ↥(vectorGerms t (D k))) :
    V.projectGerm g t i hi hc hg a = V.projectGerm g t i hi hc hg b ↔
      QuotientAddGroup.mk' (V.germPeriods g t i hi hc hg).range a =
        QuotientAddGroup.mk' (V.germPeriods g t i hi hc hg).range b := by
  rw [projectGerm_eq_iff,eq_comm (a := QuotientAddGroup.mk' _ a),
    QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,Subtype.ext hn.symm⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,congrArg Subtype.val hn.symm⟩

/-- Quotient of vector germs by the projected period subgroup. -/
abbrev CoordinateQuotient (hi : g t ∈ (V.ch i).base.source) (hc : ContinuousAt g t)
    (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) u) :=
  ↥(vectorGerms t (D k)) ⧸ (V.germPeriods g t i hi hc hg).range

def coordinateOrbitEquiv (hi : g t ∈ (V.ch i).base.source) (hc : ContinuousAt g t)
    (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) u) :
    V.CoordinateQuotient g t i hi hc hg ≃ V.OrbitGerm g t := by
  let m := QuotientAddGroup.mk' (V.germPeriods g t i hi hc hg).range
  have hm : Function.Surjective m := QuotientAddGroup.mk'_surjective _
  let f := V.projectGerm g t i hi hc hg
  have he : ∀ a b, f a = f b ↔ m a = m b := V.projectGerm_eq_mk g t i hi hc hg
  let d := fun x => f (Function.surjInv hm x)
  have hd : ∀ a, d (m a) = f a := fun a =>
    (he _ a).mpr (Function.surjInv_eq hm (m a))
  refine Equiv.ofBijective d ⟨?_,?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := hm x
    obtain ⟨b,rfl⟩ := hm y
    rw [hd,hd] at h
    exact (he _ _).mp h
  · intro y
    obtain ⟨a,rfl⟩ := V.projectGerm_surjective g t i hi hc hg y
    exact ⟨m a,hd a⟩

theorem coordinateOrbitEquiv_mk (a : ↥(vectorGerms t (D k))) :
    V.coordinateOrbitEquiv g t i hi hc hg
      (QuotientAddGroup.mk' (V.germPeriods g t i hi hc hg).range a) =
      V.projectGerm g t i hi hc hg a := by
  apply (V.projectGerm_eq_mk g t i hi hc hg _ _).mpr
  exact Function.surjInv_eq (QuotientAddGroup.mk'_surjective _) _

/-- The F coordinate and the B coordinate modulo moving integral periods
parametrize exactly the holomorphic test germs in the product atlas. -/
theorem analyticTestGerms :
    Function.Injective (V.germPeriods g t i hi hc hg) ∧
    (∀ a, V.coordinateOrbitEquiv g t i hi hc hg
        (QuotientAddGroup.mk' (V.germPeriods g t i hi hc hg).range a) =
        V.projectGerm g t i hi hc hg a) ∧
    ∃ e : ↥(vectorGerms t (D k)) × V.CoordinateQuotient g t i hi hc hg ≃ V.ProductGerm g t,
      ∀ a b, (e (a,QuotientAddGroup.mk' (V.germPeriods g t i hi hc hg).range b)).val =
        Germ.map₂ (V.fromCoordinate i) a.val (V.projectGerm g t i hi hc hg b).val := by
  refine ⟨V.germPeriods_injective g t i hi hc hg,
    V.coordinateOrbitEquiv_mk g t i hi hc hg,
    (Equiv.prodCongr (Equiv.refl _) (V.coordinateOrbitEquiv g t i hi hc hg)).trans
      (V.productGermEquiv g t i hi).symm,?_⟩
  intro a b
  change ((V.productGermEquiv g t i hi).symm
    (a,V.coordinateOrbitEquiv g t i hi hc hg
      (QuotientAddGroup.mk' (V.germPeriods g t i hi hc hg).range b))).val = _
  rw [coordinateOrbitEquiv_mk,productGermEquiv_symm]

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
end
