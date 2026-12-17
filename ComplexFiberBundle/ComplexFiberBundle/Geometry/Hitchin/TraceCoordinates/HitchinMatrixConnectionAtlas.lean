import ComplexFiberBundle.Geometry.GaugeTheory.HitchinParallelFrameOverlap
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinFlatTransportAtlas
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinRadialFamily

/-! # Global transport in the original matrix frames of a flat connection -/

noncomputable section

open CategoryTheory Set Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

universe u
variable {ι B A : Type u} [TopologicalSpace B]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Express a transport variation in parameter-independent endpoint frames. -/
def TransportVariation.inFrames {X : Type*} [Groupoid X] {R : Type*} [Ring R]
    (D : TransportVariation X R) (g : X → Rˣ) : TransportVariation X R where
  transport {x y} f := g y * D.transport f * (g x)⁻¹
  transport_id x := by rw [D.transport_id, mul_one, mul_inv_cancel]
  transport_comp f h := by rw [D.transport_comp]; group
  variation {x y} f := (g y : R) * D.variation f * (↑(g x)⁻¹ : R)
  variation_comp {x y z} f h := by
    rw [D.variation_comp]
    simp only [Units.val_mul]
    calc
      _ = (g z : R) * D.variation h * ((↑(g y)⁻¹ : R) * (g y : R)) *
          (D.transport f : R) * (↑(g x)⁻¹ : R) +
        (g z : R) * (D.transport h : R) * ((↑(g y)⁻¹ : R) * (g y : R)) *
          D.variation f * (↑(g x)⁻¹ : R) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            noncomm_ring
      _ = _ := by noncomm_ring

/-- A matrix connection on an open cover with convex coordinate images.
The ordinary frame transitions satisfy the connection transformation law. -/
structure MatrixConnectionAtlas (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cover : TransportCover ι B) (A : Type u)
    [NormedRing A] [NormedAlgebra ℝ A] where
  chart : ι → OpenPartialHomeomorph B E
  source_eq : ∀ i, (chart i).source = cover.domain i
  convex : ∀ i, Convex ℝ (chart i).target
  center : ι → E
  center_mem : ∀ i, center i ∈ (chart i).target
  connection : ι → C(E,E →L[ℝ] A)
  smooth : ∀ i, ContDiff ℝ 1 (connection i)
  flat : ∀ i x, x ∈ (chart i).target → ∀ v w, matrixCurvature (connection i) x v w = 0
  change : ι → ι → B → Aˣ
  change_self : ∀ i x, x ∈ cover.domain i → change i i x = 1
  change_comp : ∀ i j k x, x ∈ cover.domain i ∩ cover.domain j ∩ cover.domain k →
    change j k x * change i j x = change i k x
  coordinate_differentiable : ∀ i j, DifferentiableOn ℝ (chart j ∘ (chart i).symm)
    ((chart i).target ∩ (chart i).symm ⁻¹' cover.domain j)
  change_differentiable : ∀ i j, DifferentiableOn ℝ (fun x => (change i j ((chart i).symm x) : A))
    ((chart i).target ∩ (chart i).symm ⁻¹' cover.domain j)
  gaugeLaw : ∀ i j x, x ∈ (chart i).target ∩ (chart i).symm ⁻¹' cover.domain j → ∀ v,
    connection j ((chart j ∘ (chart i).symm) x) (fderiv ℝ (chart j ∘ (chart i).symm) x v) *
      (change i j ((chart i).symm x) : A) =
      (change i j ((chart i).symm x) : A) * connection i x v -
        fderiv ℝ (fun y => (change i j ((chart i).symm y) : A)) x v

namespace MatrixConnectionAtlas

variable {cover : TransportCover ι B} (atlas : MatrixConnectionAtlas E cover A)

/-- The radial parallel frame, expressed in the original chart. -/
def frame (i : ι) (x : B) : Aˣ :=
  (isUnit_radialTransport (atlas.connection i) (atlas.center i) (atlas.chart i x)).unit

theorem frame_val (i : ι) (x : B) :
    (atlas.frame i x : A) =
      radialTransport (atlas.connection i) (atlas.center i) (atlas.chart i x - atlas.center i) :=
  IsUnit.unit_spec _

/-- A change of coordinates between the radial parallel frames. -/
def parallelChange (i j : ι) (x : B) : Aˣ :=
  (atlas.frame j x)⁻¹ * atlas.change i j x * atlas.frame i x

theorem isLocallyConstant_parallelChange (i j : ι) :
    IsLocallyConstant (fun x : ↥(cover.domain i ∩ cover.domain j) =>
      atlas.parallelChange i j x.val) := by
  let e := atlas.chart i
  let f := atlas.chart j
  let W := e.target ∩ e.symm ⁻¹' cover.domain j
  have openW : IsOpen W := e.isOpen_inter_preimage_symm (cover.isOpen_domain j)
  have intoV : MapsTo (f ∘ e.symm) W f.target := by
    intro x hx
    apply f.map_source
    change e.symm x ∈ f.source
    rw [atlas.source_eq j]
    exact hx.2
  let moved (x : ↥(cover.domain i ∩ cover.domain j)) : W :=
    ⟨e x.val, by
      have hi : x.val ∈ e.source := (atlas.source_eq i).symm ▸ x.property.1
      exact ⟨e.map_source hi, by
        change e.symm (e x.val) ∈ cover.domain j
        rw [e.left_inv hi]
        exact x.property.2⟩⟩
  have moved_continuous : Continuous moved := by
    apply Continuous.subtype_mk
    exact (e.continuousOn.mono (by rw [atlas.source_eq i]; exact inter_subset_left)).restrict
  have local_eq := (isLocallyConstant_parallelRadialTransition
    (atlas.connection i) (atlas.connection j) (atlas.smooth i) (atlas.smooth j)
    e.open_target f.open_target (atlas.convex i) (atlas.convex j) (atlas.flat i) (atlas.flat j)
    (atlas.center_mem i) (atlas.center_mem j) openW inter_subset_left
    (f ∘ e.symm) intoV (fun y => (atlas.change i j (e.symm y) : A))
    (atlas.coordinate_differentiable i j) (atlas.change_differentiable i j)
    (atlas.gaugeLaw i j)).comp_continuous moved_continuous
  have val_eq (x : ↥(cover.domain i ∩ cover.domain j)) :
      (atlas.parallelChange i j x.val : A) =
        Ring.inverse (radialTransport (atlas.connection j) (atlas.center j)
          ((f ∘ e.symm) (moved x).val - atlas.center j)) *
          (atlas.change i j (e.symm (moved x).val) : A) *
            radialTransport (atlas.connection i) (atlas.center i) ((moved x).val - atlas.center i) := by
    have hi : x.val ∈ e.source := (atlas.source_eq i).symm ▸ x.property.1
    change (atlas.parallelChange i j x.val : A) =
      Ring.inverse (radialTransport (atlas.connection j) (atlas.center j)
        (f (e.symm (e x.val)) - atlas.center j)) * (atlas.change i j (e.symm (e x.val)) : A) *
          radialTransport (atlas.connection i) (atlas.center i) (e x.val - atlas.center i)
    rw [e.left_inv hi]
    simp [parallelChange, Units.val_mul, ← Ring.inverse_unit, frame_val, e, f]
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [local_eq.eventually_eq x] with y hy
  apply Units.ext
  exact (val_eq y).trans (hy.trans (val_eq x).symm)

/-- Zero curvature and the ordinary frame gauge law give a flat atlas
for covering-space transport. -/
def parallelAtlas : FlatTransportAtlas cover Aˣ where
  transition := atlas.parallelChange
  transition_self i x hx := by simp [parallelChange, atlas.change_self i x hx]
  transition_comp i j k x hx := by
    unfold parallelChange
    calc
      _ = (atlas.frame k x)⁻¹ * (atlas.change j k x * atlas.change i j x) * atlas.frame i x := by
        group
      _ = _ := by rw [atlas.change_comp i j k x hx]
  locallyConstant := atlas.isLocallyConstant_parallelChange

/-- Transport in the original reference frame at each endpoint. -/
def transport {x y : FundamentalGroupoid B} (f : x ⟶ y) : Aˣ :=
  atlas.frame (cover.indexAt y.as) y.as * atlas.parallelAtlas.transport f *
    (atlas.frame (cover.indexAt x.as) x.as)⁻¹

@[simp] theorem transport_id (x : FundamentalGroupoid B) :
    atlas.transport (𝟙 x) = 1 := by simp [transport]

theorem transport_comp {x y z : FundamentalGroupoid B} (f : x ⟶ y) (g : y ⟶ z) :
    atlas.transport (f ≫ g) = atlas.transport g * atlas.transport f := by
  unfold transport
  rw [atlas.parallelAtlas.transport_comp]
  group

/-- On a path in one chart, transport in the original endpoint
frames is the radial ODE transport, with the two endpoint frame changes. -/
theorem transport_path_of_range_subset {x y : B} (γ : Path x y) (i : ι)
    (patch : ∀ t, γ t ∈ cover.domain i) :
    (atlas.transport (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y from ⟦γ⟧) : A) =
      (atlas.change i (cover.indexAt y) y : A) *
        radialTransport (atlas.connection i) (atlas.chart i x)
          (atlas.chart i y - atlas.chart i x) * (atlas.change (cover.indexAt x) i x : A) := by
  let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦γ⟧
  have factor : atlas.transport f = atlas.change i (cover.indexAt y) y *
      (atlas.frame i y * (atlas.frame i x)⁻¹) * atlas.change (cover.indexAt x) i x := by
    unfold transport
    rw [atlas.parallelAtlas.transport_path_of_range_subset γ i patch]
    change _ * (atlas.parallelChange i (cover.indexAt y) y *
      atlas.parallelChange (cover.indexAt x) i x) * _ = _
    unfold parallelChange
    group
  have hx : atlas.chart i x ∈ (atlas.chart i).target := by
    apply (atlas.chart i).map_source
    rw [atlas.source_eq i, ← γ.source]
    exact patch 0
  have hy : atlas.chart i y ∈ (atlas.chart i).target := by
    apply (atlas.chart i).map_source
    rw [atlas.source_eq i, ← γ.target]
    exact patch 1
  have radial := radialTransport_triangle_of_flat (atlas.connection i) (atlas.smooth i)
    (atlas.convex i) (atlas.flat i) (atlas.center_mem i) hx hy
  rw [factor, Units.val_mul, Units.val_mul, Units.val_mul, atlas.frame_val, radial]
  simp only [mul_assoc]
  rw [← atlas.frame_val]
  simp only [← Units.val_mul]
  rw [← mul_assoc (atlas.frame i x), mul_inv_cancel, one_mul]

section Variation

private theorem exists_hasDerivAt_unit_inverse {u : ℝ → Aˣ}
    (du : ∃ d : A, HasDerivAt (fun s => (u s : A)) d 0) :
    ∃ d : A, HasDerivAt (fun s => (↑(u s)⁻¹ : A)) d 0 := by
  obtain ⟨d,hd⟩ := du
  let dinv := hasFDerivAt_ringInverse (𝕜 := ℝ) (u 0)
  refine ⟨_, (dinv.comp_hasDerivAt 0 hd).congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun s => (Ring.inverse_unit (u s)).symm

variable (family : ℝ → MatrixConnectionAtlas E cover A)
  (dFrame : ∀ i x, x ∈ cover.domain i →
    ∃ d : A, HasDerivAt (fun s => ((family s).frame i x : A)) d 0)
  (dChange : ∀ i j x, x ∈ cover.domain i → x ∈ cover.domain j →
    ∃ d : A, HasDerivAt (fun s => ((family s).change i j x : A)) d 0)

include dFrame dChange in
/-- The framed global transport is differentiable when the radial
frames and ordinary frame changes are differentiable in the parameter. -/
theorem exists_hasDerivAt_transport {x y : FundamentalGroupoid B} (f : x ⟶ y) :
    ∃ d : A, HasDerivAt (fun s => ((family s).transport f : A)) d 0 := by
  have dParallel (i j : ι) (x : B) (hi : x ∈ cover.domain i) (hj : x ∈ cover.domain j) :
      ∃ d : A, HasDerivAt (fun s => ((family s).parallelAtlas.transition i j x : A)) d 0 := by
    obtain ⟨_,hleft⟩ := exists_hasDerivAt_unit_inverse (dFrame j x hj)
    obtain ⟨_,hmiddle⟩ := dChange i j x hi hj
    obtain ⟨_,hright⟩ := dFrame i x hi
    exact ⟨_, (hleft.mul hmiddle).mul hright⟩
  obtain ⟨_,h⟩ := FlatTransportAtlas.exists_hasDerivAt_transport
    (fun s => (family s).parallelAtlas) dParallel f
  obtain ⟨_,hleft⟩ := dFrame (cover.indexAt y.as) y.as (cover.mem_domain _)
  obtain ⟨_,hright⟩ := exists_hasDerivAt_unit_inverse
    (dFrame (cover.indexAt x.as) x.as (cover.mem_domain _))
  exact ⟨_, (hleft.mul h).mul hright⟩

include dFrame dChange in
/-- The derivative on the global fundamental groupoid in the original
frames, with the transport and derivative tied to one connection family. -/
def transportVariation : TransportVariation (FundamentalGroupoid B) A :=
  TransportVariation.ofFamily
    (fun {x y} (f : x ⟶ y) s => (family s).transport f)
    (fun x s => (family s).transport_id x)
    (fun f g s => (family s).transport_comp f g)
    (fun f => (exists_hasDerivAt_transport family dFrame dChange f).choose)
    (fun f => (exists_hasDerivAt_transport family dFrame dChange f).choose_spec)

include dFrame dChange in
theorem hasDerivAt_transportVariation {x y : FundamentalGroupoid B} (f : x ⟶ y) :
    HasDerivAt (fun s => ((family s).transport f : A))
      ((transportVariation family dFrame dChange).variation f) 0 :=
  (exists_hasDerivAt_transport family dFrame dChange f).choose_spec

end Variation

section FixedFrames

/-- Analytic data for a differentiable connection family on a fixed
underlying framed bundle. Differentiation takes place in the uniform
norm on compact coordinate regions. -/
structure FixedFrameFamily (family : ℝ → MatrixConnectionAtlas E cover A) where
  chart_eq : ∀ s i, (family s).chart i = (family 0).chart i
  center_eq : ∀ s i, (family s).center i = (family 0).center i
  change_eq : ∀ s i j x, x ∈ cover.domain i → x ∈ cover.domain j →
    (family s).change i j x = (family 0).change i j x
  compactRegion : ι → Set E
  isCompactRegion : ∀ i, IsCompact (compactRegion i)
  target_subset : ∀ i, ((family 0).chart i).target ⊆ compactRegion i
  localFamily : ∀ i, ℝ → C(compactRegion i,E →L[ℝ] A)
  localVariation : ∀ i, C(compactRegion i,E →L[ℝ] A)
  derivative : ∀ i,
    letI : CompactSpace (compactRegion i) := isCompact_iff_compactSpace.mp (isCompactRegion i)
    HasDerivAt (localFamily i) (localVariation i) 0
  connection_eq : ∀ i s (z : compactRegion i), localFamily i s z = (family s).connection i z.val
  variation : ι → C(E,E →L[ℝ] A)
  variation_eq : ∀ i (z : compactRegion i), localVariation i z = variation i z.val

namespace FixedFrameFamily

variable {family : ℝ → MatrixConnectionAtlas E cover A} (data : FixedFrameFamily family)

theorem hasDerivAt_radialTransport (i : ι) {x y : E}
    (hx : x ∈ ((family 0).chart i).target) (hy : y ∈ ((family 0).chart i).target) :
    HasDerivAt (fun s => radialTransport ((family s).connection i) x (y - x))
      (radialTransportVariation ((family 0).connection i) (data.variation i) x (y - x)) 0 := by
  letI : CompactSpace (data.compactRegion i) := isCompact_iff_compactSpace.mp (data.isCompactRegion i)
  have inside (t : Time) : x + t.val • (y - x) ∈ data.compactRegion i := by
    apply data.target_subset i
    simpa only [AffineMap.lineMap_apply_module', add_comm x] using
      ((family 0).convex i).lineMap_mem hx hy t.property
  exact hasDerivAt_radialTransport_of_local_family x (y - x) inside
    (fun s => (family s).connection i) (data.variation i)
    (data.localFamily i) (data.localVariation i) (data.derivative i)
    (data.connection_eq i) (data.variation_eq i)

include data in
theorem differentiableFrame (i : ι) (x : B) (hx : x ∈ cover.domain i) :
    ∃ d : A, HasDerivAt (fun s => ((family s).frame i x : A)) d 0 := by
  have ht : (family 0).chart i x ∈ ((family 0).chart i).target := by
    apply ((family 0).chart i).map_source
    rwa [(family 0).source_eq i]
  refine ⟨_, (data.hasDerivAt_radialTransport i ((family 0).center_mem i) ht).congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun s => by
    change ((family s).frame i x : A) = _
    rw [(family s).frame_val, data.chart_eq s i, data.center_eq s i]

omit [CompleteSpace A] in
include data in
theorem differentiableChange (i j : ι) (x : B) (hi : x ∈ cover.domain i) (hj : x ∈ cover.domain j) :
    ∃ d : A, HasDerivAt (fun s => ((family s).change i j x : A)) d 0 := by
  refine ⟨0, (hasDerivAt_const (0 : ℝ) ((family 0).change i j x : A)).congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun s => congrArg Units.val (data.change_eq s i j x hi hj)

/-- Global transport variation constructed from one fixed-frame family. -/
def transportVariation : TransportVariation (FundamentalGroupoid B) A :=
  MatrixConnectionAtlas.transportVariation family data.differentiableFrame data.differentiableChange

/-- The global variation restricts to the radial ODE variation on a
path in one chart, with the same original frame changes as transport. -/
theorem variation_path_of_range_subset {x y : B} (γ : Path x y) (i : ι)
    (patch : ∀ t, γ t ∈ cover.domain i) :
    data.transportVariation.variation
        (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y from ⟦γ⟧) =
      ((family 0).change i (cover.indexAt y) y : A) *
        radialTransportVariation ((family 0).connection i) (data.variation i)
          ((family 0).chart i x) ((family 0).chart i y - (family 0).chart i x) *
        ((family 0).change (cover.indexAt x) i x : A) := by
  let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦γ⟧
  have px : x ∈ cover.domain i := by rw [← γ.source]; exact patch 0
  have py : y ∈ cover.domain i := by rw [← γ.target]; exact patch 1
  have coord (z : B) (hz : z ∈ cover.domain i) :
      (family 0).chart i z ∈ ((family 0).chart i).target := by
    apply ((family 0).chart i).map_source
    rwa [(family 0).source_eq i]
  have h := data.hasDerivAt_radialTransport i (coord x px) (coord y py)
  have h' := ((hasDerivAt_const (0 : ℝ) ((family 0).change i (cover.indexAt y) y : A)).mul h).mul
    (hasDerivAt_const (0 : ℝ) ((family 0).change (cover.indexAt x) i x : A))
  apply (hasDerivAt_transportVariation family data.differentiableFrame data.differentiableChange f).unique
  refine (h'.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun s => by
      change ((family s).transport f : A) = _
      rw [(family s).transport_path_of_range_subset γ i patch, data.chart_eq s i,
        data.change_eq s i (cover.indexAt y) y py (cover.mem_domain y),
        data.change_eq s (cover.indexAt x) i x (cover.mem_domain x) px]
      rfl
  · simp

/-- The change from the reference frame to chart i at an endpoint. -/
def referenceChange (i : ι) (x : FundamentalGroupoid B) : Aˣ :=
  (family 0).change (cover.indexAt x.as) i x.as

/-- The same global variation expressed in the local original frames.
Only endpoints lying in the chart are used in the radial formula. -/
def localTransport (i : ι) : TransportVariation (FundamentalGroupoid B) A :=
  data.transportVariation.inFrames (referenceChange (family := family) i)

/-- In a single original frame, both components of the global
transport variation agree with the radial formulas. -/
theorem localTransport_path_of_range_subset {x y : B} (γ : Path x y) (i : ι)
    (patch : ∀ t, γ t ∈ cover.domain i) :
    let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦γ⟧
    (data.localTransport i |>.transport f : A) =
        radialTransport ((family 0).connection i) ((family 0).chart i x)
          ((family 0).chart i y - (family 0).chart i x) ∧
      (data.localTransport i).variation f =
        radialTransportVariation ((family 0).connection i) (data.variation i)
          ((family 0).chart i x) ((family 0).chart i y - (family 0).chart i x) := by
  dsimp only
  let f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦γ⟧
  let gx := referenceChange (family := family) i (FundamentalGroupoid.mk x)
  let gy := referenceChange (family := family) i (FundamentalGroupoid.mk y)
  let back := (family 0).change i (cover.indexAt y) y
  have hy : y ∈ cover.domain i := by rw [← γ.target]; exact patch 1
  have cancel : gy * back = 1 := by
    exact ((family 0).change_comp i (cover.indexAt y) i y
      ⟨⟨hy,cover.mem_domain y⟩,hy⟩).trans ((family 0).change_self i y hy)
  have simplify (m : A) :
      (gy : A) * ((back : A) * m * (gx : A)) * (↑gx⁻¹ : A) = m := by
    calc
      _ = (↑(gy * back) : A) * m * (↑(gx * gx⁻¹) : A) := by
        simp only [Units.val_mul]
        noncomm_ring
      _ = _ := by simp [cancel]
  refine ⟨?_,?_⟩
  · change (gy : A) * ((family 0).transport f : A) * (↑gx⁻¹ : A) = _
    rw [(family 0).transport_path_of_range_subset γ i patch]
    exact simplify _
  · change (gy : A) * data.transportVariation.variation f * (↑gx⁻¹ : A) = _
    rw [data.variation_path_of_range_subset γ i patch]
    exact simplify _

end FixedFrameFamily
end FixedFrames

end MatrixConnectionAtlas

end NonlinearHodge.PaperGeometry.RelativeHolonomy
