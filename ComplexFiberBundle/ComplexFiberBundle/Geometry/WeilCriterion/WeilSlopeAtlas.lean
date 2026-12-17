import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedPresentation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Holomorphic splittings of df in an adapted bundle atlas -/

noncomputable section
open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

local notation "p" => TangentSequence.projection (E := E) (B := B) f

/-- Smooth coordinate representatives are extended only as germs on a
single chart domain. No regularity is required of an extension elsewhere. -/
def HolomorphicSlope {i : ι} (a : U.U i → B →L[ℂ] V) : Prop :=
  ∀ x : U.U i, ∃ g : X → B →L[ℂ] V,
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ, B →L[ℂ] V) g x.val ∧
    ∃ (O : Opens X) (_ : x.val ∈ O) (h : O ≤ U.U i), ∀ y : O, g y.val = a ⟨y.val,h y.property⟩

/-- The chart law for a horizontal graph is the vertical component of the
actual tangent coordinate change, evaluated on the old horizontal lift. -/
@[ext] structure SlopeAtlas where
  slope : (i : ι) → U.U i → B →L[ℂ] V
  hol : ∀ i, HolomorphicSlope (E := E) (slope i)
  overlap (i j : ι) (x : X) (hi : x ∈ U.U i) (hj : x ∈ U.U j) (v : B) :
    slope j ⟨x,hj⟩ (k.baseD j ⟨x,hj⟩ ((k.baseD i ⟨x,hi⟩).symm v)) =
    (k.totalD j ⟨x,hj⟩ ((k.totalD i ⟨x,hi⟩).symm (v, slope i ⟨x,hi⟩ v))).2

/-- The sheaf's actual holomorphic right inverses of the tangent projection. -/
abbrev HolomorphicLift :=
  {σ : (x : X) → Splittings.Splitting (p x) //
    k.holomorphicSequence.ambient.pred (U := ⊤) (fun y => (σ y.val).val)}

private def graphMap (t : B →L[ℂ] V) : B →L[ℂ] B × V :=
  (ContinuousLinearMap.id ℂ B).prod t

private def chartLift (a : k.SlopeAtlas) (i : ι) (x : U.U i) :
    Splittings.Splitting (p x.val) :=
  ⟨(k.totalD i x).symm.toLinearMap.comp ((graphMap (a.slope i x)).toLinearMap.comp
    (k.baseD i x).toLinearMap), by
    intro v
    apply (k.baseD i x).injective
    erw [← k.base_block i x]
    exact congrArg Prod.fst ((k.totalD i x).apply_symm_apply _)⟩

omit [FiniteDimensional ℂ B] in
private theorem chartLift_eq (a : k.SlopeAtlas) (i j : ι) (x : X)
    (hi : x ∈ U.U i) (hj : x ∈ U.U j) : k.chartLift a i ⟨x,hi⟩ = k.chartLift a j ⟨x,hj⟩ := by
  apply Subtype.ext
  ext v
  apply (k.totalD j ⟨x,hj⟩).injective
  change k.totalD j _ ((k.chartLift a i _).val v) = k.totalD j _ ((k.totalD j _).symm _)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · erw [k.base_block, (k.chartLift a i ⟨x,hi⟩).property]
    rfl
  · have h := (a.overlap i j x hi hj (k.baseD i ⟨x,hi⟩ v)).symm
    erw [(k.baseD i ⟨x,hi⟩).symm_apply_apply] at h
    exact h

private def glueFamily (a : k.SlopeAtlas) (x : X) : Splittings.Splitting (p x) :=
  k.chartLift a (U.covers x).choose ⟨x,(U.covers x).choose_spec⟩

omit [FiniteDimensional ℂ B] in
private theorem glue_chart (a : k.SlopeAtlas) (i : ι) (x : U.U i) (v : B) :
    k.totalD i x ((k.glueFamily a x.val).val ((k.baseD i x).symm v)) = (v, a.slope i x v) := by
  rw [glueFamily, k.chartLift_eq a _ i x.val _ x.property]
  change k.totalD i x ((k.totalD i x).symm (graphMap _ (k.baseD i x ((k.baseD i x).symm v)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Glue the graph of the local slopes to a holomorphic splitting on X. -/
def liftFromSlopes (a : k.SlopeAtlas) : k.HolomorphicLift := by
  refine ⟨k.glueFamily a, ?_⟩
  intro x i hi
  obtain ⟨g,hg,O,hxO,hO,he⟩ := a.hol i ⟨x.val,hi⟩
  let I := ContinuousLinearMap.inl ℂ B V
  let J := (ContinuousLinearMap.compL ℂ B V (B × V)) (ContinuousLinearMap.inr ℂ B V)
  refine ⟨fun y => I + J (g y), mdifferentiableAt_const.add
    (J.differentiableAt.comp_mdifferentiableAt hg), O,hxO,le_top,hO,?_⟩
  intro y
  apply ContinuousLinearMap.ext
  intro v
  change (I v + (J (g y.val)) v) = k.totalD i ⟨y.val,hO y.property⟩
    ((k.glueFamily a y.val).val ((k.baseD i ⟨y.val,hO y.property⟩).symm v))
  rw [k.glue_chart, he y]
  simp [I, J, ContinuousLinearMap.compL_apply, Prod.mk_add_mk]

private def slopeOf (σ : k.HolomorphicLift) (i : ι) (x : U.U i) : B →L[ℂ] V :=
  (ContinuousLinearMap.snd ℂ B V).comp ((HolomorphicFrames.homFrames k.baseFrame k.totalFrame).coord i x
    (σ.val x.val).val)

private theorem lift_chart_graph (σ : k.HolomorphicLift) (i : ι) (x : U.U i) (v : B) :
    k.totalD i x ((σ.val x.val).val ((k.baseD i x).symm v)) = (v, k.slopeOf σ i x v) := by
  apply Prod.ext
  · erw [k.base_block, (σ.val x.val).property, ContinuousLinearEquiv.apply_symm_apply]
  · rfl

/-- Recover the holomorphic slopes and their overlap identity from a global
holomorphic splitting. -/
def slopesFromLift (σ : k.HolomorphicLift) : k.SlopeAtlas where
  slope := k.slopeOf σ
  hol i x := by
    obtain ⟨g,hg,O,hxO,_,hO,he⟩ := σ.property (⟨x.val,trivial⟩ : (⊤ : Opens X)) i x.property
    let J := (ContinuousLinearMap.compL ℂ B (B × V) V) (ContinuousLinearMap.snd ℂ B V)
    exact ⟨fun y => J (g y), J.differentiableAt.comp_mdifferentiableAt hg,
      O,hxO,hO,fun y => congrArg J (he y)⟩
  overlap i j x hi hj v := by
    erw [← k.lift_chart_graph σ i ⟨x,hi⟩ v, ContinuousLinearEquiv.symm_apply_apply]
    change (k.totalD j ⟨x,hj⟩ ((σ.val x).val ((k.baseD j _).symm (k.baseD j _ _)))).2 = _
    erw [ContinuousLinearEquiv.symm_apply_apply]

/-- In an adapted chart the local slope of a holomorphic splitting is the
vertical coordinate of the lift of each base coordinate vector. -/
theorem slopesFromLift_coordinates (σ : k.HolomorphicLift) (i : ι) (x : U.U i) (v : B) :
    k.totalD i x ((σ.val x.val).val ((k.baseD i x).symm v)) =
      (v, (k.slopesFromLift σ).slope i x v) :=
  k.lift_chart_graph σ i x v

/-- Holomorphic splittings of the actual tangent sequence are equivalent to
locally holomorphic slopes satisfying the differential chart law. -/
def slopeEquivHolomorphicLift : k.SlopeAtlas ≃ k.HolomorphicLift where
  toFun := k.liftFromSlopes
  invFun := k.slopesFromLift
  left_inv a := by
    apply SlopeAtlas.ext
    funext i x
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg Prod.snd (k.glue_chart a i x v)
  right_inv σ := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    ext v
    obtain ⟨i,hi⟩ := U.covers x
    apply (k.totalD i ⟨x,hi⟩).injective
    have h := (k.glue_chart (k.slopesFromLift σ) i ⟨x,hi⟩ (k.baseD i ⟨x,hi⟩ v)).trans
      (k.lift_chart_graph σ i ⟨x,hi⟩ _).symm
    erw [(k.baseD i ⟨x,hi⟩).symm_apply_apply] at h
    exact h

theorem hasGlobalSplitting_iff_slopes :
    k.holomorphicSequence.HasGlobalSplitting ↔ Nonempty k.SlopeAtlas := by
  change (∃ σ, _) ↔ _
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨k.slopesFromLift ⟨σ,h⟩⟩
  · rintro ⟨a⟩
    exact ⟨(k.liftFromSlopes a).val, (k.liftFromSlopes a).property⟩

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
