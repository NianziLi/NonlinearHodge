import NonlinearBKNMorphism.Geometry.HodgeVariation.LocalHomotopyWindow
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.FiniteCentralGroup
open MarkedSeparation MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [CompactSpace X] [T2Space X] {f : C(X,Y)} {K : Set X}

/-- An operation on the space of maps that deforms nearby maps to
agree with the prescribed one on K, preserving all existing agreements. -/
def CanMatch (f : C(X,Y)) (K : Set X) : Prop :=
  ∃ h : C(X,Y) → C(X,Y), ContinuousAt h f ∧ h f = f ∧
    ∀ᶠ g in 𝓝 f, g.Homotopic (h g) ∧ EqOn (h g) f K ∧
      ∀ x, g x = f x → h g x = f x

namespace Window
variable (D : Window f K)

def step : C(↥D.locus,C(X,Y)) :=
  ContinuousMap.curry ⟨fun z => D.deformation (z.1,1,z.2), D.deformation_continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩

omit [ChartedSpace ℂ Y] in
theorem step_homotopic (g : ↥D.locus) : g.val.Homotopic (D.step g) := by
  classical
  refine ⟨⟨⟨fun z => D.deformation (g,z), D.deformation_continuous.comp
    (continuous_const.prodMk continuous_id)⟩,?_,fun _ => rfl⟩⟩
  intro x
  change D.deformation (g,0,x) = g.val x
  by_cases hx : x ∈ interior D.C
  · simp only [deformation,hx,ite_true,blend,show (0 : I).val = 0 from rfl,
      zero_mul,sub_zero,one_smul,zero_smul,add_zero]
    exact D.e.left_inv (g.property (interior_subset hx)).1
  · simp only [deformation,hx,ite_false]

omit [ChartedSpace ℂ Y] in
theorem step_match (g : ↥D.locus) : EqOn (D.step g) f K := by
  classical
  intro x hx
  change D.deformation (g,1,x) = f x
  have hw : D.weight x = 1 := D.one hx
  simp only [deformation,D.inside hx,ite_true,blend,show (1 : I).val = 1 from rfl,
    hw,one_mul,sub_self,zero_smul,one_smul,zero_add]
  exact D.e.left_inv (D.vals (interior_subset (D.inside hx))).1

omit [ChartedSpace ℂ Y] in
theorem step_fix (g : ↥D.locus) (x : X) (hx : g.val x = f x) :
    D.step g x = f x := by
  classical
  change D.deformation (g,1,x) = f x
  by_cases hm : x ∈ interior D.C
  · simp only [deformation,hm,ite_true,blend,hx]
    rw [Convex.combo_self (sub_add_cancel _ _),D.e.left_inv (D.vals (interior_subset hm)).1]
  · simp only [deformation,hm,ite_false,hx]

omit [ChartedSpace ℂ Y] in
include D in
theorem canMatch : CanMatch f K := by
  classical
  let h : C(X,Y) → C(X,Y) := fun g => if hg : g ∈ D.locus then D.step ⟨g,hg⟩ else g
  have hf : f ∈ D.locus := D.vals
  have he (g : C(X,Y)) (hg : g ∈ D.locus) : h g = D.step ⟨g,hg⟩ := dite_eq_left hg
  have hr : h ∘ (Subtype.val : ↥D.locus → _) = D.step := funext fun g => he g.val g.property
  refine ⟨h,?_,?_,?_⟩
  · apply (D.open_locus.isOpenEmbedding_subtypeVal.continuousAt_iff (g := h)
      (x := ⟨f,hf⟩)).mp
    rw [hr]
    exact D.step.continuous.continuousAt
  · rw [he f hf]
    exact ContinuousMap.ext fun x => D.step_fix _ x rfl
  · filter_upwards [D.open_locus.mem_nhds hf] with g hg
    rw [he g hg]
    exact ⟨D.step_homotopic ⟨g,hg⟩,D.step_match ⟨g,hg⟩,D.step_fix ⟨g,hg⟩⟩
end Window

omit [ChartedSpace ℂ Y] [CompactSpace X] [T2Space X] in
theorem CanMatch.union {L : Set X} (hk : CanMatch f K) (hl : CanMatch f L) :
    CanMatch f (K ∪ L) := by
  obtain ⟨h,hc,hf,he⟩ := hk
  obtain ⟨k,kc,kf,ke⟩ := hl
  have ht : Tendsto h (𝓝 f) (𝓝 f) := by simpa only [hf] using hc.tendsto
  refine ⟨k ∘ h,(show ContinuousAt k (h f) by rwa [hf]).comp hc,?_,?_⟩
  · rw [Function.comp_apply,hf,kf]
  · filter_upwards [he,ht.eventually ke] with g hg hh
    refine ⟨hg.1.trans hh.1,?_,fun x hx => hh.2.2 x (hg.2.2 x hx)⟩
    intro x hx
    exact hx.elim (fun h => hh.2.2 x (hg.2.1 h)) (fun h => hh.2.1 h)

/-- For compact Hausdorff source and curve target, each homotopy
class is open in the compact-open topology. -/
theorem homotopic_near (f : C(X,Y)) : ∀ᶠ g in 𝓝 f, g.Homotopic f := by
  have h : CanMatch f univ := by
    refine isCompact_univ.induction_on (p := CanMatch f) ?_ ?_ ?_ ?_
    · exact ⟨id,continuousAt_id,rfl,Eventually.of_forall fun g =>
        ⟨ContinuousMap.Homotopic.refl g,fun _ h => h.elim,fun _ h => h⟩⟩
    · intro s t hst ht
      obtain ⟨k,hk,hf,he⟩ := ht
      refine ⟨k,hk,hf,?_⟩
      filter_upwards [he] with g hg
      exact ⟨hg.1,hg.2.1.mono hst,hg.2.2⟩
    · exact fun _ _ => CanMatch.union
    · intro x _
      obtain ⟨K,hK,⟨D⟩⟩ := has_window f x
      exact ⟨K,mem_nhdsWithin_of_mem_nhds hK,D.canMatch⟩
  obtain ⟨k,_,_,he⟩ := h
  filter_upwards [he] with g hg
  have eq : k g = f := ContinuousMap.ext fun x => hg.2.1 (mem_univ x)
  exact eq ▸ hg.1

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.FiniteCentralGroup
end
