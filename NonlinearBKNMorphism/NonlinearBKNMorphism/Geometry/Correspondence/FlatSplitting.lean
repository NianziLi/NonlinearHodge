import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-!
# Smooth flat connections from horizontal product coordinates

A pointwise splitting, written as the inclusion of the first summand in
product coordinates, is a smooth Ehresmann connection. We conjugate its
vertical projector on the tangent bundle by the tangent map of the chart.
In the same coordinates the horizontal lifts of the base axes are constant,
so the actual manifold Lie bracket vanishes.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter VectorField
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Graphs.FlatCoordinates

open ComplexCoordinates Sections Coupling.Global Products

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "TX" => TangentBundle IX X
local notation "TT" => TangentBundle IX (B × V)

variable (H : Horizontal P)

/-- A product chart in which the differential carries the splitting to
inclusion of the base factor. -/
def ConstantLift {x : X} {r : S} (c : AdaptedSmooth P x r) : Prop :=
  ∀ z ∈ c.a.source, ∀ v : B, realD (B × V) (B × V) c.a z (H.lift z v) =
    (realD B B (chartAt B r) (P.f z) v,0)

def HasConstantLifts : Prop :=
  ∀ r x, P.f x ∈ (chartAt B r).source → ∃ c : AdaptedSmooth P x r, ConstantLift H c

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [FiniteDimensional ℝ V] in
private theorem clip_smooth :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun p : TT => (⟨p.1,(0,p.2.2)⟩ : TT)) := by
  intro p
  have hv : ContMDiffAt (ModelWithCorners.prod IX IX) IX ∞ (fun q : TT => (show B × V from q.2)) p := by
    simpa only [trivializationAt_model_space_apply] using!
      (Bundle.contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (I := ModelWithCorners.prod IX IX) (x := p)
        (n := ∞))).2
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨Bundle.contMDiffAt_proj _,?_⟩
  simp only [trivializationAt_model_space_apply]
  have hs : ContMDiffAt IX 𝓘(ℝ,V) ∞ Prod.snd (show B × V from p.2) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact contMDiffAt_const.prodMk_space (hs.comp p hv)

variable {H} {x : X} {r : S} {c : AdaptedSmooth P x r}

theorem ConstantLift.projector (hc : ConstantLift H c) {y : X} (hy : y ∈ c.a.source)
    (v : B × V) :
    realD (B × V) (B × V) c.a y (v - (show B × V from H.lift y (realD (B × V) B P.f y v))) =
      (0,(realD (B × V) (B × V) c.a y v).2) := by
  let _ := realBaseManifold B S
  let k := chartAt B r
  let p := ContinuousLinearMap.fst ℝ B V
  have he : p ∘ c.a =ᶠ[𝓝 y] k ∘ P.f :=
    (c.a.open_source.eventually_mem hy).mono fun z hz => (c.over z hz).2
  have hp : MDifferentiableAt IX 𝓘(ℝ,B) p (c.a y) :=
    mdifferentiableAt_iff_differentiableAt.mpr p.differentiableAt
  have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k (P.f y) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := 1) (x := r)).contMDiffAt
      (k.open_source.mem_nhds (c.over y hy).1)).mdifferentiableAt one_ne_zero
  have hd := realD_congr (D := B × V) (A := B) he
  rw [realD_comp y hp ((c.forward.contMDiffAt (c.a.open_source.mem_nhds hy)).mdifferentiableAt
    (by simp)), realD_comp y hk (P.smooth.mdifferentiable (by simp) y),
    realD_model, p.hasFDerivAt.fderiv] at hd
  have h₁ : (realD (B × V) (B × V) c.a y v).1 =
      realD B B (chartAt B r) (P.f y) (realD (B × V) B P.f y v) := DFunLike.congr_fun hd v
  rw [map_sub,hc y hy,← h₁]
  exact Prod.ext (sub_self _) (sub_zero _)

/-- The projector on the whole tangent bundle is smooth in local coordinates. -/
theorem HasConstantLifts.smooth (h : HasConstantLifts H) :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun t : TX => (⟨t.1,t.2 - H.lift t.1 (bundleD (B := B) (V := V) P.f t.1 t.2)⟩ : TX)) := by
  intro t
  obtain ⟨c,hc⟩ := h _ t.1 (mem_chart_source B _)
  have hf := c.forward.contMDiffAt (c.a.open_source.mem_nhds c.mem)
  have hg := c.backward.contMDiffAt (c.a.open_target.mem_nhds (c.a.map_source c.mem))
  have h₁ := (hf.contMDiffAt_tangentMap (X := t) (m := ∞) (by simp))
  have h₂ := (clip_smooth (B := B) (V := V) _).comp t h₁
  apply ((hg.contMDiffAt_tangentMap (X := ⟨c.a t.1,(0,
    (realD (B × V) (B × V) c.a t.1 t.2).2)⟩) (m := ∞) (by simp)).comp t h₂).congr_of_eventuallyEq
  have hπ : ContinuousAt (fun u : TX => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  filter_upwards [hπ.eventually (c.a.open_source.eventually_mem c.mem)] with u hu
  have hl := realD_left_inv c.a hu
    ((c.forward.contMDiffAt (c.a.open_source.mem_nhds hu)).mdifferentiableAt (by simp))
    ((c.backward.contMDiffAt
      (c.a.open_target.mem_nhds (c.a.map_source hu))).mdifferentiableAt (by simp))
  let w : B × V := u.2 - H.lift u.1 (realD (B × V) B P.f u.1 u.2)
  change (⟨u.1,w⟩ : TX) = ⟨c.a.symm (c.a u.1),realD (B × V) (B × V) c.a.symm (c.a u.1)
    (0,(realD (B × V) (B × V) c.a u.1 u.2).2)⟩
  exact congrArg₂ (fun (x : X) (v : B × V) => (⟨x,v⟩ : TX)) (c.a.left_inv hu).symm
    ((hl w).symm.trans (congrArg (realD (B × V) (B × V) c.a.symm (c.a u.1))
      (hc.projector hu u.2)))

def HasConstantLifts.connection (h : HasConstantLifts H) : RealConnection B V P.f where
  smoothProjection := P.smooth
  lift := H.lift
  right := H.base
  smooth := h.smooth

/-- Pushforward of each base axis by the chosen chart. -/
theorem ConstantLift.axis_eq (hc : ConstantLift H c) (h : HasConstantLifts H)
    {t : B × V} (ht : t ∈ c.a.target) (b : B) : axis c h.connection b t = (b,0) := by
  let _ := realBaseManifold B S
  let k := chartAt B r
  let s := P.f (c.a.symm t)
  have hs : s ∈ k.source := (c.over _ (c.a.map_target ht)).1
  have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k s :=
    ((contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := 1) (x := r)).contMDiffAt
      (k.open_source.mem_nhds hs)).mdifferentiableAt one_ne_zero
  have hj : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k.symm (k s) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ,B)) (n := 1) (x := r)).contMDiffAt
      (k.open_target.mem_nhds (k.map_source hs))).mdifferentiableAt one_ne_zero
  have hi := realD_left_inv k.symm (k.map_source hs) hj (by rw [k.left_inv hs]; exact hk)
  rw [k.left_inv hs] at hi
  exact (hc _ (c.a.map_target ht) (baseAxis r b s)).trans (Prod.ext (hi b) rfl)

/-- Flatness tested on all commuting base coordinates, using the intrinsic
Lie bracket of vector fields on the total space. -/
theorem HasConstantLifts.flat (h : HasConstantLifts H) :
    FlatConnection (P := P) h.connection := by
  intro r x hx a b
  obtain ⟨c,hc⟩ := h r x hx
  have g (v : B) : axis c h.connection v =ᶠ[𝓝 (c.a x)] fun _ => (v,0) :=
    (c.a.open_target.eventually_mem (c.a.map_source c.mem)).mono fun _ ht => hc.axis_eq h ht v
  have hi := realD_left_inv c.a c.mem
    ((c.forward.contMDiffAt (c.a.open_source.mem_nhds c.mem)).mdifferentiableAt (by simp))
    ((c.backward.contMDiffAt
      (c.a.open_target.mem_nhds (c.a.map_source c.mem))).mdifferentiableAt (by simp))
  apply hi.injective
  rw [curvature, (g a).lieBracket_vectorField_eq (𝕜 := ℝ) (g b)]
  simp [lieBracket]
  exact (map_zero (realD (B × V) (B × V) c.a x)).symm

end NonlinearBKNMorphism.Graphs.FlatCoordinates
