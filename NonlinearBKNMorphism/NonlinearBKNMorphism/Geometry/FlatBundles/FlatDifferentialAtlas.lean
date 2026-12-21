import NonlinearBKNMorphism.Geometry.FlatBundles.FlatHorizontalDerivative
import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentSequence

/-! # Horizontal product trivializations of a differential splitting

The analytic input is a holomorphic product over each entire neighborhood
of the base such that differentiation with fixed fiber coordinate gives
the specified splitting. Ordinary Frobenius charts around one point of
the total space do not provide the whole-fiber neighborhoods. Completeness
is needed for continuation of such charts across the whole fiber.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u
variable (X B Y : ComplexManifold.{u}) (f : X.carrier → B.carrier)
  (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)
local notation "IX" => 𝓘(ℂ,X.model)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model)

/-- The whole-fiber horizontal product atlas supplied by complete
holomorphic Frobenius continuation for the given geometric connection. -/
structure HorizontalProducts (ι : Type u) where
  chart : ι → Bundle.Trivialization Y.carrier f
  indexAt : B.carrier → ι
  covers : ∀ b, b ∈ (chart (indexAt b)).baseSet
  forward : ∀ i x, x ∈ (chart i).source → MDifferentiableAt IX IP (chart i) x
  inverse : ∀ i z, z ∈ (chart i).target →
    MDifferentiableAt IP IX (chart i).toOpenPartialHomeomorph.symm z
  horizontal : ∀ i b, b ∈ (chart i).baseSet → ∀ (y : Y.carrier) (v : B.model),
    mfderiv IB IX (fun t => (chart i).toOpenPartialHomeomorph.symm (t,y)) b v =
      (split ((chart i).toOpenPartialHomeomorph.symm (b,y))).val v

namespace HorizontalProducts

variable {X B Y f split} {ι : Type u} (A : HorizontalProducts X B Y f split ι)

/-- The genuine trivializations of the original map give the transition
cocycle of a mathlib fiber-bundle core. -/
def core : FiberBundleCore ι B.carrier Y.carrier where
  baseSet i := (A.chart i).baseSet
  isOpen_baseSet i := (A.chart i).open_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.covers
  coordChange i j := (A.chart i).coordChange (A.chart j)
  coordChange_self i b hb := (A.chart i).coordChange_same_apply hb
  coordChange_comp i j k b hb :=
    (A.chart i).coordChange_coordChange (A.chart j) (A.chart k) hb.1.1 hb.1.2
  continuousOn_coordChange i j := by
    let e := A.chart i
    let d := A.chart j
    apply (d.continuousOn_toFun.comp (e.continuousOn_invFun.mono ?_) ?_).snd
    · exact fun z hz => e.mem_target.2 hz.1.1
    · intro z hz
      apply d.mem_source.2
      change f (e.toOpenPartialHomeomorph.symm z) ∈ d.baseSet
      rw [e.proj_symm_apply (e.mem_target.2 hz.1.1)]
      exact hz.1.2

theorem plaque_diff (i : ι) {b : B.carrier} (hb : b ∈ (A.chart i).baseSet)
    (y : Y.carrier) :
    MDifferentiableAt IB IX (fun t => (A.chart i).toOpenPartialHomeomorph.symm (t,y)) b :=
  (A.inverse i (b,y) ((A.chart i).mem_target.2 hb)).comp b
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

theorem label_diff (i : ι) {x : X.carrier} (hx : f x ∈ (A.chart i).baseSet) :
    MDifferentiableAt IX IY (fun t => (A.chart i t).2) x :=
  mdifferentiableAt_snd.comp x (A.forward i x ((A.chart i).mem_source.2 hx))

/-- Deriving the vanishing of the horizontal derivative of the forward
fiber label from the inverse-chart condition uses the chain rule. -/
theorem label_kills_horizontal (i : ι) {x : X.carrier} (hx : f x ∈ (A.chart i).baseSet)
    (v : B.model) : mfderiv IX IY (fun t => (A.chart i t).2) x ((split x).val v) = 0 := by
  let e := A.chart i
  let b := f x
  let y := (e x).2
  let h (t : B.carrier) := e.toOpenPartialHomeomorph.symm (t,y)
  let l (z : X.carrier) := (e z).2
  have eq : h b = x := e.symm_apply_mk_proj (e.mem_source.2 hx)
  have locally : l ∘ h =ᶠ[𝓝 b] fun _ => y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with c hc
    change (e (e.toOpenPartialHomeomorph.symm (c,y))).2 = y
    rw [e.apply_symm_apply' hc]
  have dh : MDifferentiableAt IB IX h b := A.plaque_diff i hx y
  have dl : MDifferentiableAt IX IY l (h b) := eq ▸ A.label_diff i hx
  have chain := mfderiv_comp b dl dh
  rw [locally.mfderiv_eq, mfderiv_const] at chain
  have hv := congrArg (fun m : B.model →L[ℂ] Y.model => m v) chain
  change 0 = mfderiv IX IY l (h b) (mfderiv IB IX h b v) at hv
  have horiz := A.horizontal i b hx y v
  change mfderiv IB IX h b v = (split (h b)).val v at horiz
  rw [horiz, eq] at hv
  exact hv.symm

/-- The flatness of the transition in a product atlas now follows from
the actual differential splitting, without assuming locally constant changes. -/
theorem flat : Flat A.core := by
  apply flat_of_mfderiv_zero B Y A.core
  · intro i j y b hb
    let e := A.chart i
    have hx : f (e.toOpenPartialHomeomorph.symm (b,y)) ∈ (A.chart j).baseSet := by
      rw [e.proj_symm_apply' hb.1]
      exact hb.2
    exact (A.label_diff j hx).comp b (A.plaque_diff i hb.1 y)
  · intro i j y b hb
    let e := A.chart i
    let h (t : B.carrier) := e.toOpenPartialHomeomorph.symm (t,y)
    let l (x : X.carrier) := (A.chart j x).2
    have hx : f (h b) ∈ (A.chart j).baseSet := by
      change f (e.toOpenPartialHomeomorph.symm (b,y)) ∈ _
      rw [e.proj_symm_apply' hb.1]
      exact hb.2
    change mfderiv IB IY (l ∘ h) b = 0
    rw [mfderiv_comp b (A.label_diff j hx) (A.plaque_diff i hb.1 y)]
    ext v
    change mfderiv IX IY l (h b) (mfderiv IB IX h b v) = 0
    rw [show mfderiv IB IX h b v = (split (h b)).val v from A.horizontal i b hb.1 y v]
    exact A.label_kills_horizontal j hx v

theorem fiberHolomorphic : FiberHolomorphic Y A.core := by
  intro i j b hb y
  let e := A.chart i
  have hx : f (e.toOpenPartialHomeomorph.symm (b,y)) ∈ (A.chart j).baseSet := by
    rw [e.proj_symm_apply' hb.1]
    exact hb.2
  change MDifferentiableAt IY IY ((fun t => (A.chart j t).2) ∘ (e.toOpenPartialHomeomorph.symm ∘ fun v => (b,v))) y
  exact (A.label_diff j hx).comp y ((A.inverse i (b,y) (e.mem_target.2 hb.1)).comp y
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id))

end HorizontalProducts
end NonlinearHodge.PaperGeometry.FlatCharts
