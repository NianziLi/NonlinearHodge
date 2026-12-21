import NonlinearBKNMorphism.Geometry.Correspondence.BundleCharts
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothProjection
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Horizontal lifts in product coordinates

The horizontal fields in a product box are computed by applying the
differential of the forward chart to the connection. Their bracket
is transported by naturality of the manifold Lie bracket.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Sections VectorField
open scoped Manifold ContDiff Topology

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace S] [ChartedSpace B S]

/-- A product box with a smooth inverse chart and the base chart in
which its coordinate axes are constant. -/
structure Coordinates (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type v} {S : Type w} [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] (f : X → S) (s : S) where
  c : Box (B × V) B V f s
  center : S
  k : c.k = chartAt B center
  j : c.j = (chartAt B center).symm
  base : c.O ⊆ (chartAt B center).target
  q : OpenPartialHomeomorph X (B × V)
  inv : c.p = q.symm
  reg : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q q.source
  maps : c.O ×ˢ c.Df ⊆ q.target

section ComplexBundle

open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver E F Z N Y)

  [IsManifold 𝓘(ℝ,E) ∞ N]

/-- Boxes with smooth coordinates cover every fiber of the bundle. -/
theorem bundle_coordinates (s : N) (x : {x : Z // P.f x = s}) :
    ∃ d : Coordinates E F P.f s,
      ∀ᶠ y in 𝓝 x, ∃ z ∈ d.c.Df, d.c.lift z s = y.val := by
  obtain ⟨idx,Q,hQ,hf,hi,hsrc,hproj⟩ :=
    bundle_atlas P (chartAt E) (fun r => ⟨r,mem_chart_source _ _⟩)
      (fun _ => contMDiffOn_chart) (fun _ => contMDiffOn_chart_symm)
  let k := chartAt E (idx x.val)
  let q := Q x.val
  have hx : x.val ∈ q.source := hQ _
  have hk : s ∈ k.source := x.property ▸ (show P.f x.val ∈ k.source from hsrc _ _ hx)
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp q.open_target _ (q.map_source hx)
  let O := k.target ∩ Metric.ball (q x.val).1 r
  let Df := Metric.ball (q x.val).2 r
  have hm : (q x.val).2 ∈ Df := Metric.mem_ball_self hr
  have ho : IsOpen O := k.open_target.inter Metric.isOpen_ball
  have hks : k s ∈ O := by
    refine ⟨k.map_source hk,?_⟩
    have h : (q x.val).1 = k s := (hproj _ _ hx).trans (congrArg k x.property)
    rw [← h]; exact Metric.mem_ball_self hr
  have maps : O ×ˢ Df ⊆ q.target := by
    intro t ht
    apply hin
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ht.1.2,ht.2⟩
  let c : Box (E × F) E F P.f s := {
    base := k.source ∩ k ⁻¹' O
    baseOpen := k.continuousOn.isOpen_inter_preimage k.open_source ho
    mem := ⟨hk,hks⟩
    O := O
    openO := ho
    k := k
    j := k.symm
    sectionMap := fun _ h => h.2
    sectionSmooth := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := idx x.val)).mono inter_subset_left
    parametrization := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := idx x.val)).mono
      inter_subset_left
    right := fun _ h => k.left_inv h.1
    Df := Df
    openDf := Metric.isOpen_ball
    connected := (convex_ball _ _).isConnected ⟨_,hm⟩
    p := q.symm
    smooth := (hi _).mono maps
    projection := by
      intro t ht
      have h := q.map_target (maps ht)
      have eq : (q (q.symm t)).1 = k (P.f (q.symm t)) := hproj _ _ h
      rw [q.right_inv (maps ht)] at eq
      change P.f (q.symm t) = k.symm t.1
      rw [eq,k.left_inv (hsrc _ _ h)] }
  refine ⟨⟨c,idx x.val,rfl,rfl,inter_subset_left,q,rfl,hf _,maps⟩,?_⟩
  have hy := (q.continuousAt hx).comp (continuousAt_subtype_val (x := x))
  filter_upwards [continuousAt_subtype_val.preimage_mem_nhds (q.open_source.mem_nhds hx),
    hy.snd.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hm)] with y hy' hz
  refine ⟨(q y.val).2,hz,?_⟩
  change q.symm (k s,(q y.val).2) = y.val
  have e : (q y.val).1 = k s := (hproj _ _ hy').trans (congrArg k y.property)
  rw [← e,Prod.mk.eta,q.left_inv hy']

end ComplexBundle

variable {f : X → S} {s : S}

/-- The lift of a constant coordinate direction in the chart at r. -/
def baseAxis (r : S) (a : B) (y : S) : B :=
  D B B (chartAt B r).symm (chartAt B r y) a

variable [IsManifold 𝓘(ℝ,B × V) ∞ X]

def horizontalAxis (H : RealConnection B V f) (r : S) (a : B) (x : X) :
    TangentSpace 𝓘(ℝ,B × V) x :=
  H.lift x (baseAxis r a (f x))

namespace Coordinates

variable (d : Coordinates B V f s) {t : B × V} (ht : t ∈ d.c.O ×ˢ d.c.Df)

include ht

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem source : d.c.p t ∈ d.q.source := by
  rw [d.inv]
  exact d.q.map_target (d.maps ht)

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem read : d.q (d.c.p t) = t := by
  rw [d.inv]
  exact d.q.right_inv (d.maps ht)

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem base_mem : f (d.c.p t) ∈ (chartAt B d.center).source := by
  have eq : f (d.c.p t) = d.c.j t.1 := d.c.projection ht
  rw [eq, d.j]
  exact (chartAt B d.center).map_target (d.base ht.1)

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem base_axis (a : B) :
    baseAxis d.center a (f (d.c.p t)) = D B B d.c.j t.1 a := by
  have eq : f (d.c.p t) = d.c.j t.1 := d.c.projection ht
  rw [baseAxis, eq, d.j, (chartAt B d.center).right_inv (d.base ht.1)]

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem q_smooth : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ d.q (d.c.p t) :=
  d.reg.contMDiffAt (d.q.open_source.mem_nhds (d.source ht))

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem p_smooth : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ d.c.p t :=
  d.c.smooth.contMDiffAt ((d.c.openO.prod d.c.openDf).mem_nhds ht)

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem dq_dp (v : B × V) :
    D (B × V) (B × V) d.q (d.c.p t) (D (B × V) (B × V) d.c.p t v) = v := by
  have eq : d.q ∘ d.c.p =ᶠ[𝓝 t] id :=
    ((d.c.openO.prod d.c.openDf).eventually_mem ht).mono fun _ h => d.read h
  have e := eq.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
  rw [mfderiv_comp t ((d.q_smooth ht).mdifferentiableAt (by simp))
    ((d.p_smooth ht).mdifferentiableAt (by simp)), mfderiv_id] at e
  exact DFunLike.congr_fun e v

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem dp_dq (v : B × V) :
    D (B × V) (B × V) d.c.p t (D (B × V) (B × V) d.q (d.c.p t) v) = v := by
  have eq : d.c.p ∘ d.q =ᶠ[𝓝 (d.c.p t)] id := by
    filter_upwards [d.q.open_source.mem_nhds (d.source ht)] with y hy
    rw [Function.comp_apply, d.inv, d.q.left_inv hy]; rfl
  have e := eq.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
  have hp : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) d.c.p (d.q (d.c.p t)) := by
    rw [d.read ht]
    exact (d.p_smooth ht).mdifferentiableAt (by simp)
  rw [mfderiv_comp (d.c.p t) hp ((d.q_smooth ht).mdifferentiableAt (by simp)),
    mfderiv_id] at e
  have h : D (B × V) (B × V) d.c.p (d.q (d.c.p t))
      (D (B × V) (B × V) d.q (d.c.p t) v) = v := DFunLike.congr_fun e v
  rwa [d.read ht] at h

variable (H : RealConnection B V f)

/-- The horizontal vector fields in the chosen product coordinates. -/
def fields (a : B) (z : B × V) : B × V :=
  D (B × V) (B × V) d.q (d.c.p z) (H.lift (d.c.p z) (D B B d.c.j z.1 a))

theorem fields_smooth (a : B) : ContDiffAt ℝ ∞ (d.fields H a) t := by
  apply (chart_horizontal H (d.p_smooth ht) (d.q_smooth ht) (a,0)).congr_of_eventuallyEq
  filter_upwards [(d.c.openO.prod d.c.openDf).mem_nhds ht] with z hz
  rw [fields,d.c.projection_derivative H.smoothProjection z hz]

theorem fields_lift (a : B) :
    D (B × V) (B × V) d.c.p t (d.fields H a t) =
      H.lift (d.c.p t) (D B B d.c.j t.1 a) :=
  d.dp_dq ht _

theorem fields_proj [IsManifold 𝓘(ℝ,B) ∞ S] (a : B) :
    (d.fields H a t).1 = a := by
  have h := d.c.projection_derivative H.smoothProjection t ht (d.fields H a t)
  rw [d.fields_lift ht H a] at h
  have he : D B B d.c.j t.1 a = D B B d.c.j t.1 (d.fields H a t).1 :=
    (H.right _ _).symm.trans h
  let k := chartAt B d.center
  have eq : k ∘ d.c.j =ᶠ[𝓝 t.1] id := by
    rw [d.j]
    exact (k.open_target.eventually_mem (d.base ht.1)).mono fun _ hy => k.right_inv hy
  have e := eq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hk : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k (d.c.j t.1) := by
    rw [d.j]
    exact contMDiffOn_chart.contMDiffAt (k.open_source.mem_nhds (k.map_target (d.base ht.1)))
  rw [mfderiv_comp _ (hk.mdifferentiableAt (by simp))
    ((d.c.parametrization.contMDiffAt (d.c.openO.mem_nhds ht.1)).mdifferentiableAt (by simp)),
    mfderiv_id] at e
  have hi (v : B) : D B B k (d.c.j t.1) (D B B d.c.j t.1 v) = v :=
    DFunLike.congr_fun e v
  exact (hi _).symm.trans ((congrArg (D B B k (d.c.j t.1)) he.symm).trans (hi a))

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem inverse_dq :
    (D (B × V) (B × V) d.q (d.c.p t)).inverse = D (B × V) (B × V) d.c.p t := by
  apply ContinuousLinearMap.inverse_eq
  · exact ContinuousLinearMap.ext (d.dq_dp ht)
  · exact ContinuousLinearMap.ext (d.dp_dq ht)

private theorem pull_axis (a : B) :
    mpullback 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) d.q (d.fields H a) =ᶠ[𝓝 (d.c.p t)]
      horizontalAxis H d.center a := by
  have hr := (d.q_smooth ht).continuousAt
  have hn : d.c.O ×ˢ d.c.Df ∈ 𝓝 (d.q (d.c.p t)) := by
    rw [d.read ht]
    exact (d.c.openO.prod d.c.openDf).mem_nhds ht
  filter_upwards [hr.preimage_mem_nhds hn,d.q.open_source.mem_nhds (d.source ht)] with x hx hs
  have e : d.c.p (d.q x) = x := by rw [d.inv,d.q.left_inv hs]
  change (D (B × V) (B × V) d.q x).inverse (d.fields H a (d.q x)) =
    H.lift x (baseAxis d.center a (f x))
  have h := d.inverse_dq hx
  have k := d.fields_lift hx H a
  have m := d.base_axis hx a
  rw [e] at h k m
  rw [h,k,m]

private theorem field_differentiable (a : B) :
    MDifferentiableAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V))
      (fun z => (⟨z,d.fields H a z⟩ : TangentBundle 𝓘(ℝ,B × V) (B × V)))
      (d.q (d.c.p t)) := by
  rw [d.read ht]
  apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
  simpa only [trivializationAt_model_space_apply] using!
    (contMDiffAt_iff_contDiffAt.mpr (d.fields_smooth ht H a))

/-- Naturality of the bracket for the actual horizontal fields of the
connection. These are lifts of commuting coordinate fields. -/
theorem bracket [CompleteSpace (B × V)] (a b : B) :
    D (B × V) (B × V) d.c.p t (lieBracket ℝ (d.fields H a) (d.fields H b) t) =
      mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H d.center a) (horizontalAxis H d.center b)
        (d.c.p t) := by
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold 𝓘(ℝ,B × V) (minSmoothness ℝ 2) X := by
    rw [hmin]; infer_instance
  have h := mpullback_mlieBracket (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
    (f := ⇑d.q) (x₀ := d.c.p t) (V := d.fields H a) (W := d.fields H b)
    (d.field_differentiable ht H a) (d.field_differentiable ht H b)
    (d.q_smooth ht) (by rw [hmin]; simp)
  have h' := h.trans ((d.pull_axis ht H a).mlieBracket_vectorField_eq (d.pull_axis ht H b))
  rw [← h']
  change _ = (D (B × V) (B × V) d.q (d.c.p t)).inverse
    (mlieBracket 𝓘(ℝ,B × V) (d.fields H a) (d.fields H b) (d.q (d.c.p t)))
  rw [d.inverse_dq ht,d.read ht]
  let U (a : B) (z : B × V) : TangentSpace 𝓘(ℝ,B × V) z := d.fields H a z
  have e := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := B × V)
    (V := U a) (W := U b) (s := univ)
  rw [lieBracketWithin_univ] at e
  exact congrArg (D (B × V) (B × V) d.c.p t) (congrFun e t).symm

end Coordinates

end NonlinearBKNMorphism.Coupling.Global
