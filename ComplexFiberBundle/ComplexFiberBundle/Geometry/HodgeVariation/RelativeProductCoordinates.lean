import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.RecenterProduct
import ComplexFiberBundle.Geometry.HodgeVariation.CTWInverseProduct

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
    {H : D ≃ Part L A U} {T : HolProduct L A s}
    {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    {r : S}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable (k : ProductGerm H T C a B b r) (g : FiberCoordinates B s b)

theorem FiberCoordinates.inverse_derivative (w : Coord g.n) :
    fderiv ℂ g.inv b.val (fderiv ℂ g.ψ 0 w) = w := by
  have hi := g.hi.differentiableAt.hasFDerivAt
  rw [← g.center] at hi
  have h := hi.comp (0 : Coord g.n) g.h.differentiableAt.hasFDerivAt
  rw [g.center] at h
  have he : id =ᶠ[𝓝 (0 : Coord g.n)] g.inv ∘ g.ψ := g.inverse.mono fun _ hw => hw.symm
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq he).unique (hasFDerivAt_id _)) w

theorem FiberCoordinates.tangent_derivative (v : ↥(HolProduct.velocities B s b)) :
    fderiv ℂ g.ψ 0 (fderiv ℂ g.inv b.val v.val) = v.val := by
  obtain ⟨w,hw⟩ := (g.tangent _).mp v.property
  rw [← hw,g.inverse_derivative]

/-- Read both the base and the intrinsic de Rham coordinates in the
original quotient chart. This gives a genuine two-sided local inverse. -/
theorem product_coordinates (hs : SmoothInCharts H plots)
    (hbase : (H (C.c a)).val.val.1 = r) (T₀ : W ≃L[ℝ] Coord g.n) :
    ∃ Φ : Coord (A.baseDimension r) × W → Coord C.D.dim,
      Φ 0 = a.val ∧ ContDiffAt ℝ ∞ Φ 0 ∧ Function.Bijective (fderiv ℝ Φ 0) ∧
      (∀ᶠ z in 𝓝 0, (k.Z (Φ z)).1 = z.1 ∧ g.inv (k.Z (Φ z)).2 = T₀ z.2) ∧
      ∀ᶠ x in 𝓝 a.val, Φ ((k.Z x).1,T₀.symm (g.inv (k.Z x).2)) = x := by
  let p := fun x => (k.Z x).1
  let q := fun x => g.inv (k.Z x).2
  have hb : (k.Z a.val).2 = b.val := by rw [k.zero]
  have hp₀ : p a.val = 0 := by unfold p; rw [k.zero]
  have hq₀ : q a.val = 0 := by
    unfold q
    rw [hb,← g.center]
    exact g.inverse.self_of_nhds
  have hd := (k.smooth_near hs hbase).self_of_nhds
  have hp : ContDiffAt ℝ ∞ p a.val := hd.fst
  have hq : ContDiffAt ℝ ∞ q a.val := by
    refine ContDiffAt.comp a.val ?_ hd.snd
    rw [hb]
    exact (g.hi.contDiffAt (n := ∞)).restrict_scalars ℝ
  have dp (v) : fderiv ℝ p a.val v = (k.E v).1 := by
    rw [show fderiv ℝ p a.val = _ from k.diff.hasFDerivAt.fst.fderiv]
    exact congrArg Prod.fst (k.velocity v)
  have dq (v) : fderiv ℝ q a.val v = fderiv ℂ g.inv b.val (k.E v).2.val := by
    have hi := g.hi.differentiableAt.hasFDerivAt.restrictScalars ℝ
    rw [← hb] at hi
    have h := hi.comp a.val k.diff.hasFDerivAt.snd
    rw [hb] at h
    rw [show fderiv ℝ q a.val = _ from h.fderiv]
    exact congrArg (fderiv ℂ g.inv b.val) (congrArg Prod.snd (k.velocity v))
  have ho : Function.Surjective (fderiv ℝ p a.val) := by
    intro m
    exact ⟨k.E.symm (m,0),by rw [dp,k.E.apply_symm_apply]⟩
  have hi (v) (hv : fderiv ℝ p a.val v = 0) (hw : fderiv ℝ q a.val v = 0) :
      v = 0 := by
    rw [dp] at hv
    rw [dq] at hw
    have ht := g.tangent_derivative (k.E v).2
    rw [hw,map_zero] at ht
    apply k.E.injective
    rw [map_zero]
    exact Prod.ext hv (Subtype.ext ht.symm)
  have hh (w : Coord g.n) :
      ∃ v, fderiv ℝ p a.val v = 0 ∧ fderiv ℝ q a.val v = w := by
    let u : HolProduct.velocities B s b := ⟨fderiv ℂ g.ψ 0 w,(g.tangent _).mpr ⟨w,rfl⟩⟩
    refine ⟨k.E.symm (0,u),?_⟩
    rw [dp,dq,k.E.apply_symm_apply]
    exact ⟨rfl,g.inverse_derivative w⟩
  obtain ⟨Φ,E,h₀,hΦ,dΦ,hr,hl,_⟩ := RelativeJoint.Coordinates.inverse_product
    p q T₀ a.val hp hq hq₀ ho hi hh
  refine ⟨Φ,h₀,hΦ,?_,?_,?_⟩
  · rw [show fderiv ℝ Φ 0 = _ from dΦ.fderiv]
    exact E.bijective
  · filter_upwards [hr] with z hz
    exact ⟨hz.1.trans (by rw [hp₀,zero_add]),hz.2⟩
  · filter_upwards [hl] with x hx
    rw [hp₀,sub_zero] at hx
    exact hx

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
