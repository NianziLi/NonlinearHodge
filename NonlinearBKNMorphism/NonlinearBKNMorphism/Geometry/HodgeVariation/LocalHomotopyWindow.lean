import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffSmoothMarkedClasses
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

/-- A closed neighborhood where the values can be interpolated in
one coordinate ball. The weight is supported in its interior. -/
structure Window (f : C(X,Y)) (K : Set X) where
  e : OpenPartialHomeomorph Y ℂ
  ball : Set ℂ
  op : IsOpen ball
  cv : Convex ℝ ball
  target : ball ⊆ e.target
  C : Set X
  closed : IsClosed C
  inside : K ⊆ interior C
  vals : MapsTo f C (e.source ∩ e ⁻¹' ball)
  weight : C(X,ℝ)
  zero : EqOn weight 0 (interior C)ᶜ
  one : EqOn weight 1 K
  bound : ∀ x, weight x ∈ Icc (0 : ℝ) 1

theorem has_window (f : C(X,Y)) (x : X) : ∃ K ∈ 𝓝 x, Nonempty (Window f K) := by
  let e := chartAt ℂ (f x)
  have hx : f x ∈ e.source := mem_chart_source ℂ _
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let U := e.source ∩ e ⁻¹' Metric.ball (e (f x)) r
  have hu : f ⁻¹' U ∈ 𝓝 x :=
    ((e.isOpen_inter_preimage Metric.isOpen_ball).preimage f.continuous).mem_nhds
      ⟨hx,show e (f x) ∈ Metric.ball (e (f x)) r from Metric.mem_ball_self hr⟩
  obtain ⟨C,hc,hC,hf⟩ := exists_mem_nhds_isClosed_subset hu
  obtain ⟨K,hk,hK,hkc⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hc)
  obtain ⟨w,hw,hw',hb⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hK (disjoint_compl_left.mono_right hkc)
  exact ⟨K,hk,⟨⟨e,_,Metric.isOpen_ball,convex_ball _ _,ht,C,hC,hkc,hf,w,hw,hw',hb⟩⟩⟩

namespace Window
variable (D : Window f K)

def locus : Set C(X,Y) := {g | MapsTo g D.C (D.e.source ∩ D.e ⁻¹' D.ball)}

omit [ChartedSpace ℂ Y] [T2Space X] in
theorem open_locus : IsOpen D.locus :=
  ContinuousMap.isOpen_setOfPred_mapsTo D.closed.isCompact (D.e.isOpen_inter_preimage D.op)

def blend (z : ↥D.locus × I × X) : ℂ :=
  let t := z.2.1.val * D.weight z.2.2
  (1 - t) • D.e (z.1.val z.2.2) + t • D.e (f z.2.2)

omit [ChartedSpace ℂ Y] [CompactSpace X] [T2Space X] in
theorem blend_mem (z : ↥D.locus × I × X) (h : z.2.2 ∈ D.C) : D.blend z ∈ D.e.target := by
  let t := z.2.1.val * D.weight z.2.2
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg z.2.1.property.1 (D.bound _).1,
      (mul_le_of_le_one_left (D.bound _).1 z.2.1.property.2).trans (D.bound _).2⟩
  exact D.target (D.cv (z.1.property h).2 (D.vals h).2 (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t))

def deformation (z : ↥D.locus × I × X) : Y := by
  classical
  exact if z.2.2 ∈ interior D.C then D.e.symm (D.blend z) else z.1.val z.2.2

omit [ChartedSpace ℂ Y] in
theorem deformation_continuous : Continuous D.deformation := by
  classical
  have he : Continuous (fun z : ↥D.locus × I × X => z.1.val z.2.2) :=
    (continuous_subtype_val.comp continuous_fst).eval (continuous_snd.comp continuous_snd)
  let J : Set (↥D.locus × I × X) := {z | z.2.2 ∈ interior D.C}
  have hj : IsOpen J := isOpen_interior.preimage (continuous_snd.comp continuous_snd)
  have hcl : closure J ⊆ {z | z.2.2 ∈ D.C} :=
    closure_minimal (fun z hz => show z.2.2 ∈ D.C from interior_subset (show z.2.2 ∈ interior D.C from hz))
      (D.closed.preimage (continuous_snd.comp continuous_snd))
  unfold deformation
  refine continuous_if ?_ ?_ he.continuousOn
  · intro z hz
    have hm := hcl (frontier_subset_closure hz)
    have h₀ : D.weight z.2.2 = 0 := D.zero (show z ∉ J by
      rw [hj.frontier_eq] at hz
      exact hz.2)
    simp only [blend,h₀,mul_zero,sub_zero,one_smul,zero_smul,add_zero]
    exact D.e.left_inv (z.1.property hm).1
  · intro z hz
    have hm := hcl hz
    have ht : ContinuousAt (fun w : ↥D.locus × I × X =>
        w.2.1.val * D.weight w.2.2) z := by fun_prop
    have hu := (D.e.continuousAt (z.1.property hm).1).comp
      (f := fun w : ↥D.locus × I × X => w.1.val w.2.2) he.continuousAt
    have hv := (D.e.continuousAt (D.vals hm).1).comp
      (f := fun w : ↥D.locus × I × X => f w.2.2)
      (f.continuous.comp (continuous_snd.comp continuous_snd)).continuousAt
    have h : ContinuousAt D.blend z :=
      ((continuousAt_const.sub ht).smul hu).add (ht.smul hv)
    exact ((D.e.continuousAt_symm (D.blend_mem z hm)).comp h).continuousWithinAt

end Window
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.FiniteCentralGroup
end
