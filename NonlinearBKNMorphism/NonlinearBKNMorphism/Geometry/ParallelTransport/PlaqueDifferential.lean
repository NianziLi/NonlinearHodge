import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueMonodromy

/-! # Integrating the chartwise differential condition -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IZ" => 𝓘(ℂ,Z.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Z.model)

variable (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)

/-- In a pointwise Frobenius chart, varying the base and holding the
vertical coordinate fixed differentiates to the specified splitting. -/
def HorizontalFor : Prop :=
  ∀ i (b : B.carrier) (z : Z.carrier), (b,z) ∈ (P.chart i).target → ∀ v : B.model,
    mfderiv IB IX (fun t => (P.chart i).symm (t,z)) b v =
      (split ((P.chart i).symm (b,z))).val v

theorem label_mdiff {i x : X.carrier} (hx : x ∈ (P.chart i).source) :
    MDifferentiableAt IX IZ (fun y => (P.chart i y).2) x := by
  have hs : MDifferentiableAt IP IZ Prod.snd (P.chart i x) := mdifferentiableAt_snd
  exact hs.comp x (P.forward i _ hx)

theorem label_kills_horizontal (h : P.HorizontalFor split) {i x : X.carrier}
    (hx : x ∈ (P.chart i).source) (v : B.model) :
    mfderiv IX IZ (fun y => (P.chart i y).2) x ((split x).val v) = 0 := by
  let e := P.chart i
  let z := (e x).2
  let b := f x
  let d := P.decode i x
  let l (y : X.carrier) := (e y).2
  have hdx : d b = x := P.decode_self hx
  have hnear : ∀ᶠ t in 𝓝 b, (t,z) ∈ e.target := P.decode_target hx
  have ht : (b,z) ∈ e.target := mem_of_mem_nhds (s := (fun t : B.carrier => (t,z)) ⁻¹' e.target) hnear
  have dh : MDifferentiableAt IB IX d b :=
    (P.inverse i (b,z) ht).comp b (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have dl : MDifferentiableAt IX IZ l (d b) := hdx ▸ P.label_mdiff hx
  have loc : l ∘ d =ᶠ[𝓝 b] fun _ => z := by
    filter_upwards [P.decode_target hx] with t ht
    have he := congrArg Prod.snd (e.right_inv ht)
    exact he
  have eq := mfderiv_comp b dl dh
  rw [loc.mfderiv_eq, mfderiv_const] at eq
  have hv := congrArg (fun m : B.model →L[ℂ] Z.model => m v) eq
  change 0 = mfderiv IX IZ l (d b) (mfderiv IB IX d b v) at hv
  rw [show mfderiv IB IX d b v = (split (d b)).val v from h i b z ht v, hdx] at hv
  exact hv.symm

/-- If the charts differentiate to one and the same splitting, their
plaque germs agree on overlaps. -/
theorem compatible_of_horizontalFor (h : P.HorizontalFor split) : P.Compatible := by
  intro i j x hi hj
  let e := P.chart i
  let d := P.decode i x
  let b := f x
  let z := (e x).2
  let W : Set B.carrier := (fun t : B.carrier => (t,z)) ⁻¹' e.target
  have wOpen : IsOpen W := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have wb : b ∈ W := mem_of_mem_nhds (P.decode_target hi)
  have diff (t : B.carrier) (ht : t ∈ W) : MDifferentiableAt IB IX d t :=
    (P.inverse i (t,z) ht).comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  let U := W ∩ d ⁻¹' (P.chart j).source
  have oU : IsOpen U := (show ContinuousOn d W from
    fun t ht => (diff t ht).continuousAt.continuousWithinAt).isOpen_inter_preimage
      wOpen (P.chart j).open_source
  have hdx : d b = x := P.decode_self hi
  have hb : b ∈ U := ⟨wb,show d b ∈ (P.chart j).source from hdx ▸ hj⟩
  let l (y : X.carrier) := (P.chart j y).2
  let g := l ∘ d
  have loc := locallyConstant_of_mfderiv_zero B Z oU g
    (fun t ht => (P.label_mdiff ht.2).comp t (diff t ht.1)) (by
      intro t ht
      rw [mfderiv_comp t (P.label_mdiff ht.2) (diff t ht.1)]
      ext v
      change mfderiv IX IZ l (d t) (mfderiv IB IX d t v) = 0
      rw [show mfderiv IB IX d t v = (split (d t)).val v from h i t z ht.1 v]
      exact P.label_kills_horizontal split h ht.2 v)
  have ell : ∀ᶠ t in 𝓝 b, g t = g b := by
    have hl := (IsLocallyConstant.iff_eventually_eq _).mp loc ⟨b,hb⟩
    exact nhdsWithin_eq_nhds.2 (oU.mem_nhds hb) ▸
      (eventually_nhds_subtype_iff U ⟨b,hb⟩ (fun t => g t = g b)).mp hl
  filter_upwards [oU.mem_nhds hb,ell] with t ht hg
  change (P.chart j (d t)).2 = (P.chart j (d b)).2 at hg
  rw [hdx] at hg
  have eq : P.chart j (d t) = (t,(P.chart j x).2) :=
    Prod.ext ((P.projects j _ ht.2).trans (P.decode_proj_of_mem (i := i) (x := x) ht.1)) hg
  change d t = (P.chart j).symm (t,(P.chart j x).2)
  rw [← eq, (P.chart j).left_inv ht.2]

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
