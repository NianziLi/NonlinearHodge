import NonlinearBKNMorphism.Geometry.Correspondence.BundleClosed
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Examples.Subfibrations.MultiSection

/-!
# The product connection in Example 5.28

The first projection has a canonical horizontal splitting. Its smooth
vertical projector is the identity in the tangent direction of Y and
the zero section in the tangent direction of the base. The horizontal
lifts of base coordinate fields are constant in the product charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

open Coupling Sections VectorField
open NzLean.DifferentialGeometry.Bundle214
open scoped Manifold ContDiff Topology

variable {S Y : Type*} {E : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E]

local instance curveCharts : ChartedSpace (ℂ × E) (S × Y) := prodChartedSpace ℂ S E Y

local instance : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S
local instance : IsManifold 𝓘(ℝ,E) ∞ Y := Graphs.realBaseSmooth E Y

local instance curveProductManifold : IsManifold 𝓘(ℝ,ℂ × E) ∞ (S × Y) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,E)) (n := ∞) S Y

local notation "IM" => 𝓘(ℝ,ℂ)
local notation "IY" => 𝓘(ℝ,E)
local notation "IX" => 𝓘(ℝ,ℂ × E)
local notation "TX" => TangentBundle IX (S × Y)

private theorem smooth_vertical :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun p : TX => (⟨p.1,(0,p.2.2)⟩ : TX)) := by
  let P (J : ModelWithCorners ℝ (ℂ × E) (ℂ × E)) : Prop :=
    ∀ [IsManifold J ∞ (S × Y)],
      ContMDiff (ModelWithCorners.prod J IX) (ModelWithCorners.prod J IX) ∞
        (fun p : TangentBundle J (S × Y) => (⟨p.1,(0,p.2.2)⟩ : TangentBundle J (S × Y)))
  suffices h : P IX from h
  rw [modelWithCornersSelf_prod]
  intro _
  let z : TangentBundle IM S → TangentBundle IM S := fun p => ⟨p.1,0⟩
  have hz : ContMDiff (ModelWithCorners.prod IM IM) (ModelWithCorners.prod IM IM) ∞ z :=
    (Bundle.contMDiff_zeroSection ℝ (fun s : S => TangentSpace IM s)).comp (Bundle.contMDiff_proj _)
  have h := contMDiff_equivTangentBundleProd (I := IM) (I' := IY) (M := S) (M' := Y) (n := ∞)
  have k := contMDiff_equivTangentBundleProd_symm (I := IM) (I' := IY)
    (M := S) (M' := Y) (n := ∞)
  exact k.comp ((hz.comp h.fst).prodMk h.snd)

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] in
private theorem fst_derivative (x : S × Y) :
    (mfderiv IX IM Prod.fst x : ℂ × E →L[ℝ] ℂ) = ContinuousLinearMap.fst ℝ ℂ E := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

variable (S Y E) in
/-- The canonical connection on the product, on the entire bundle. -/
def productConnection :
    RealConnection ℂ E (@Prod.fst S Y) where
  smoothProjection := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  lift _ := LinearMap.inl ℝ ℂ E
  right x b := DFunLike.congr_fun (fst_derivative x) (b,0)
  smooth := by
    convert smooth_vertical (S := S) (Y := Y) (E := E) using 1
    funext p
    simp only [bundleD, fst_derivative]
    let v : ℂ × E := p.2
    change (⟨p.1,v - (v.1,0)⟩ : TX) = _
    have e : v - (v.1,0) = (0,v.2) := Prod.ext (sub_self _) (sub_zero _)
    exact congrArg (fun w : ℂ × E => (⟨p.1,w⟩ : TX)) e

open Global

private theorem product_coordinates (r : S) (x : S × Y) (hx : x.1 ∈ (chartAt ℂ r).source) :
    ∃ d : Coordinates ℂ E (@Prod.fst S Y) x.1, d.center = r ∧
      ∃ t ∈ d.c.O ×ˢ d.c.Df, d.c.p t = x ∧
        ∀ z ∈ d.c.O ×ˢ d.c.Df, ∀ a : ℂ, d.fields (productConnection S Y E) a z = (a,0) := by
  let _ : ChartedSpace (ℂ × E) (ℂ × E) := chartedSpaceSelf _
  let k := chartAt ℂ r
  let l := chartAt E x.2
  have hy : x.2 ∈ l.source := mem_chart_source _ _
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp l.open_target _ (l.map_source hy)
  let Df := Metric.ball (l x.2) δ
  have hm : l x.2 ∈ Df := Metric.mem_ball_self hδ
  let q := k.prod l
  have hq : ContMDiffOn IX IX ∞ q q.source := by
    rw [modelWithCornersSelf_prod]
    have h := (contMDiffOn_chart (I := IM) (x := r)).prodMap
      (contMDiffOn_chart (I := IY) (x := x.2) (n := ∞))
    rw [chartedSpaceSelf_prod] at h
    exact h
  have hi : ContMDiffOn IX IX ∞ q.symm q.target := by
    rw [modelWithCornersSelf_prod]
    have h := (contMDiffOn_chart_symm (I := IM) (x := r)).prodMap
      (contMDiffOn_chart_symm (I := IY) (x := x.2) (n := ∞))
    rw [chartedSpaceSelf_prod] at h
    exact h
  have maps : k.target ×ˢ Df ⊆ q.target := fun _ hz => ⟨hz.1,hs hz.2⟩
  let c : Box (ℂ × E) ℂ E (@Prod.fst S Y) x.1 := {
    base := k.source
    mem := hx
    baseOpen := k.open_source
    O := k.target
    openO := k.open_target
    k := k
    j := k.symm
    sectionMap := fun _ h => k.map_source h
    sectionSmooth := contMDiffOn_chart
    parametrization := contMDiffOn_chart_symm
    right := fun _ h => k.left_inv h
    Df := Df
    openDf := Metric.isOpen_ball
    connected := (convex_ball _ _).isConnected ⟨_,hm⟩
    p := q.symm
    smooth := hi.mono maps
    projection := fun _ _ => rfl }
  let d : Coordinates ℂ E (@Prod.fst S Y) x.1 :=
    ⟨c,r,rfl,rfl,Set.Subset.rfl,q,rfl,hq,maps⟩
  refine ⟨d,rfl,q x,⟨k.map_source hx,hm⟩,q.left_inv ⟨hx,hy⟩,?_⟩
  intro z hz a
  have hk := (contMDiffOn_chart_symm (I := IM) (x := r) (n := ∞)).contMDiffAt
    (k.open_target.mem_nhds hz.1)
  have hl := (contMDiffOn_chart_symm (I := IY) (x := x.2) (n := ∞)).contMDiffAt
    (l.open_target.mem_nhds (hs hz.2))
  have hd : Global.D (ℂ × E) (ℂ × E) q.symm z =
      (Global.D ℂ ℂ k.symm z.1).prodMap (Global.D E E l.symm z.2) := by
    unfold Global.D
    rw [modelWithCornersSelf_prod]
    have h := mfderiv_prodMap (p := z) (hk.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))
    rw [chartedSpaceSelf_prod] at h
    exact h
  have h : Global.D (ℂ × E) (ℂ × E) d.c.p z (a,0) =
      (productConnection S Y E).lift (d.c.p z) (Global.D ℂ ℂ d.c.j z.1 a) := by
    rw [d.inv]
    change Global.D (ℂ × E) (ℂ × E) q.symm z (a,0) = (Global.D ℂ ℂ k.symm z.1 a,0)
    rw [hd]
    exact Prod.ext rfl (map_zero (Global.D E E l.symm z.2))
  exact (congrArg (Global.D (ℂ × E) (ℂ × E) q (d.c.p z)) h.symm).trans (d.dq_dp hz (a,0))

/-- The curvature of the product splitting vanishes in every base
chart. This statement uses the actual manifold Lie bracket. -/
theorem product_flat (r : S) (x : S × Y) (hx : x.1 ∈ (chartAt ℂ r).source) (a b : ℂ) :
    curvatureAxis (productConnection S Y E) r a b x = 0 := by
  let _ := FiniteDimensional.completeSpace ℂ E
  obtain ⟨d,hr,t,ht,hx',h⟩ := product_coordinates (E := E) r x hx
  have g (v : ℂ) : d.fields (productConnection S Y E) v =ᶠ[𝓝 t] fun _ => (v,0) :=
    ((d.c.openO.prod d.c.openDf).eventually_mem ht).mono fun z hz => h z hz v
  have hd := d.bracket ht (productConnection S Y E) a b
  have hz := (g a).lieBracket_vectorField_eq (𝕜 := ℝ) (g b)
  have h0 : lieBracket ℝ (fun _ : ℂ × E => (a,(0 : E))) (fun _ => (b,0)) t = 0 := by
    simp [lieBracket]
  rw [hz,h0,map_zero,hr,hx'] at hd
  exact hd.symm

variable (S Y E) in
/-- The comoment on the zero Lie algebra of vertical fields. -/
def trivialComoment : FiberComoment ℂ E (@Prod.fst S Y) where
  space _ := ⊥
  vertical _ Z h x := by
    have he : Z = 0 := h
    rw [he,Pi.zero_apply,map_zero]
  μ _ := 0

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] in
private theorem trivial_value (Z : (x : S × Y) → TangentSpace IX x) :
    (trivialComoment S Y E).value Z = 0 := by
  funext x
  unfold FiberComoment.value
  split <;> rfl

private theorem admissible_zero {Z : (x : S × Y) → TangentSpace IX x}
    {r : S} (h : (trivialComoment S Y E).Admissible Z r) {x : S × Y}
    (hx : x.1 ∈ (chartAt ℂ r).source) : Z x = 0 := by
  have hz : FiberComoment.along Prod.fst Z x.1 = 0 := (h x hx).2
  exact congrFun hz ⟨x,rfl⟩

theorem trivial_hamiltonian (W : Subfibrations.TwoForm (ℂ × E) (S × Y)) :
    (trivialComoment S Y E).HamiltonianLaw W := by
  intro r Z h x hx
  rw [trivial_value]
  refine ⟨contMDiffAt_const,?_⟩
  intro v _
  have hv : Global.val W x ![Z x,v] = 0 :=
    (Global.val W x).map_coord_zero 0 (admissible_zero h hx)
  rw [hv, neg_zero]
  exact DFunLike.congr_fun (mfderiv_const (I := IX) (I' := 𝓘(ℝ,ℝ)) (x := x) (c := 0)) v

theorem trivial_parallel : (trivialComoment S Y E).Parallel (productConnection S Y E) := by
  intro r a Z h x hx
  constructor
  · change FiberComoment.along Prod.fst _ x.1 = 0
    funext y
    have hy : y.val.1 ∈ (chartAt ℂ r).source := by rw [show y.val.1 = x.1 from y.property]; exact hx
    have he : Z =ᶠ[𝓝 y.val] 0 :=
      (continuousAt_fst.eventually ((chartAt ℂ r).open_source.eventually_mem hy)).mono
        fun _ hz => admissible_zero h hz
    let V := horizontalAxis (productConnection S Y E) r a
    have hh : V =ᶠ[𝓝 y.val] V := Filter.EventuallyEq.rfl
    exact (hh.mlieBracket_vectorField_eq he).trans
      (congrFun (mlieBracket_zero_right (W := V)) y.val)
  · rw [trivial_value,trivial_value]
    exact DFunLike.congr_fun (mfderiv_const (I := IX) (I' := 𝓘(ℝ,ℝ)) (x := x) (c := 0)) _

theorem zero_curvature_potential :
    (trivialComoment S Y E).Represents (productConnection S Y E) 0 := by
  intro r a b x hx
  constructor
  · change FiberComoment.along Prod.fst _ x.1 = 0
    funext y
    exact product_flat r y.val (by rw [show y.val.1 = x.1 from y.property]; exact hx) a b
  · rw [trivial_value]
    rfl

end NonlinearBKNMorphism.Subexamples.MultiSection
