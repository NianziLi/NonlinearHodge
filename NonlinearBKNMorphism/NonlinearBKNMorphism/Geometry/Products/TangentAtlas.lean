import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDifferential
import NonlinearBKNMorphism.Geometry.Products.Geometry
import NonlinearBKNMorphism.Geometry.Products.Local

/-!
# Tangent space of the product bundle

The two actual projection derivatives give the canonical comparison
between the tangent of the smooth manifold and the kernel used for the
componentwise formulas. Their restriction is the relative splitting.
-/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

local instance productRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "D" => B × V × W
local notation "ID" => 𝓘(ℝ,B × V × W)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)

/-- Both projections are smooth, and the atlas coordinates extend to
the ambient product of the two total spaces. -/
theorem product_smooth :
    letI := fiberAtlas (smoothPair P Q)
    Cartesian.Smooth (B × V) (B × W) D P.f Q.f := by
  let _ := fiberAtlas (smoothPair P Q)
  apply Cartesian.Smooth.of_charts
  · intro t
    let a := firstChart P Q t
    let b := secondChart P Q t
    let g (z : X × Z) := (a.a z.1,b.a z.2)
    let l (e : (B × V) × (B × W)) := (e.1.1,e.1.2,e.2.2)
    have ha := a.forward.contMDiffAt (a.a.open_source.mem_nhds a.mem)
    have hb := b.forward.contMDiffAt (b.a.open_source.mem_nhds b.mem)
    have hg : ContMDiffAt ((IX).prod IZ) 𝓘(ℝ,(B × V) × (B × W)) ∞ g t.val :=
      (ha.comp t.val contMDiffAt_fst).prodMk_space (hb.comp t.val contMDiffAt_snd)
    have hl : ContDiff ℝ ∞ l :=
      contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd.snd)
    exact ⟨l ∘ g,(hl.contMDiff _).comp t.val hg,rfl⟩
  · intro t
    let a := firstChart P Q t
    let b := secondChart P Q t
    let e := smoothPair P Q t
    let r := e.chart t
    let l (y : D) := (y.1,y.2.1)
    let m (y : D) := (y.1,y.2.2)
    have hr : r ∈ e.chart.target := e.chart.map_source ⟨a.mem,b.mem⟩
    have hl : l r ∈ a.a.target := hr.1
    have hm : m r ∈ b.a.target := hr.2
    have h₁ : ContDiff ℝ ∞ l := contDiff_fst.prodMk contDiff_snd.fst
    have h₂ : ContDiff ℝ ∞ m := contDiff_fst.prodMk contDiff_snd.snd
    have ha := (a.backward.contMDiffAt (a.a.open_target.mem_nhds hl)).comp r (h₁.contMDiff r)
    have hb := (b.backward.contMDiffAt (b.a.open_target.mem_nhds hm)).comp r (h₂.contMDiff r)
    apply (ha.prodMk hb).congr_of_eventuallyEq
    filter_upwards [e.chart.open_target.eventually_mem hr] with y hy
    exact e.write_val _ hy

/-- The differential of the inclusion, with its exact image. -/
def tangentEquiv (t : FiberProduct P Q) : D ≃ₗ[ℝ] fiberTangent P Q t := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have hs : Function.Surjective (realD (B × W) B Q.f t.val.2) := by
    obtain ⟨H⟩ := horizontal_nonempty Q
    exact fun b => ⟨H.lift _ b,H.base _ b⟩
  have hr : Module.finrank ℝ D + Module.finrank ℝ B =
      Module.finrank ℝ (B × V) + Module.finrank ℝ (B × W) := by
    simp only [Module.finrank_prod]
    omega
  let e := (product_smooth P Q).tangent P.smooth Q.smooth t hs hr
  refine e.trans (LinearEquiv.ofEq _ _ ?_)
  ext a
  exact (tangentPullback_iff _ _ a).trans (mem_fiberTangent t a).symm

theorem tangentEquiv_val (t : FiberProduct P Q) (v : D) :
    letI := fiberAtlas (smoothPair P Q)
    (tangentEquiv P Q t v).val =
      (realD D (B × V) («over» P.f Q.f) t v, realD D (B × W) (forget P.f Q.f) t v) := rfl

theorem tangent_base (t : FiberProduct P Q) (v : D) :
    letI := fiberAtlas (smoothPair P Q)
    baseD t (tangentEquiv P Q t v) =
      bundleD (B := B) (V := V × W) (projection P Q) t v := by
  let _ := fiberAtlas (smoothPair P Q)
  have h := realD_comp t ((P.smooth _).mdifferentiableAt (by simp))
    (((product_smooth P Q).left t).mdifferentiableAt (by simp))
  exact DFunLike.congr_fun h.symm v

/-- The canonical relative tangent splitting of equation (6.1). -/
def relativeEquiv (t : FiberProduct P Q) :
    letI := fiberAtlas (smoothPair P Q)
    verticalSpace B (V × W) (projection P Q) t ≃ₗ[ℝ] verticalPair P Q t := by
  let _ := fiberAtlas (smoothPair P Q)
  let e := tangentEquiv P Q t
  let d := verticalEquiv (P := P) (Q := Q) t
  refine (show verticalSpace B (V × W) (projection P Q) t ≃ₗ[ℝ]
      LinearMap.ker (baseD (P := P) (Q := Q) t) from ?_).trans d.symm
  exact
    { toFun := fun v => ⟨e v.val,(tangent_base P Q t v.val).trans v.property⟩
      invFun := fun v => ⟨e.symm v.val,
        (tangent_base P Q t _).symm.trans
          ((congrArg (baseD t) (e.apply_symm_apply v.val)).trans v.property)⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun v w => Subtype.ext (map_add e _ _)
      map_smul' := fun c v => Subtype.ext (map_smul e _ _) }

theorem relativeEquiv_val (t : FiberProduct P Q) :
    letI := fiberAtlas (smoothPair P Q)
    ∀ v : verticalSpace B (V × W) (projection P Q) t,
      ((relativeEquiv P Q t v).1.val,(relativeEquiv P Q t v).2.val) =
        (tangentEquiv P Q t v.val).val := by
  intro v
  rfl

/-- Smoothness of a morphism graph with target the submanifold itself. -/
theorem smooth_graph (g : SmoothMorphism P Q) :
    letI := fiberAtlas (smoothPair P Q)
    ContMDiff IX ID ∞ g.graphMap := by
  let _ := fiberAtlas (smoothPair P Q)
  exact ((product_smooth P Q).map_iff g.graphMap).mpr ⟨contMDiff_id,g.smooth⟩

theorem tangent_graph (g : SmoothMorphism P Q) (x : X) (v : B × V) :
    letI := fiberAtlas (smoothPair P Q)
    (tangentEquiv P Q (g.graphMap x) (realD (B × V) D g.graphMap x v)).val =
      (v,g.d x v) := by
  let _ := fiberAtlas (smoothPair P Q)
  have hg := (smooth_graph P Q g x).mdifferentiableAt (by simp)
  have hs := product_smooth P Q
  have h₁ := realD_comp x ((hs.left _).mdifferentiableAt (by simp)) hg
  have h₂ := realD_comp x ((hs.right _).mdifferentiableAt (by simp)) hg
  have e : realD (B × V) (B × V) («over» P.f Q.f ∘ g.graphMap) x =
      ContinuousLinearMap.id ℝ (B × V) := realD_id x
  exact Prod.ext (DFunLike.congr_fun (h₁.symm.trans e) v) (DFunLike.congr_fun h₂.symm v)

theorem graph_injective_derivative (g : SmoothMorphism P Q) (x : X) :
    letI := fiberAtlas (smoothPair P Q)
    Function.Injective (realD (B × V) D g.graphMap x) := by
  let _ := fiberAtlas (smoothPair P Q)
  intro v w h
  have eq := tangent_graph P Q g x v
  rw [h,tangent_graph] at eq
  exact (congrArg Prod.fst eq).symm

end
end NonlinearBKNMorphism.Products
