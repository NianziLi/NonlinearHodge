import NonlinearBKNMorphism.Analysis.ChernLu.GeneralQuotient

/-!
# The canonical connection of a holomorphic representation

The vertical projection is a smooth bundle map. In the product charts
horizontal lifts are constant, so the connection is flat.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General.Representation

open Filter Set NonlinearHodge.PaperGeometry Graphs.Suspension
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold Topology ContDiff

universe u v w

local instance devRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance devRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : PointedBase.{u}} (L : Representation K)
    {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]
    (D : General.CoverAtlas K B R S) [D.ContinuousDeck]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]

/-- The diagonal quotient map is smooth in both variables. -/
theorem point_smooth :
    ContMDiff (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) 𝓘(ℝ,B × L.Y.model) ∞
      (Function.uncurry (L.point D)) := by
  rintro ⟨p,y⟩
  let s := D.π p
  let a := chartAt B s
  let c := chartAt L.Y.model y
  let e := L.localChart D p s y
  have ha : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a s :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℝ,L.Y.model) 𝓘(ℝ,L.Y.model) ∞ c y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
  let g := fun z : R × L.Y.carrier => (a (D.π z.1), c z.2)
  have hg : ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,L.Y.model)) 𝓘(ℝ,B × L.Y.model) ∞ g (p,y) :=
    ((ha.comp p (D.smooth p)).comp (p,y) contMDiffAt_fst).prodMk_space
      (hc.comp (p,y) contMDiffAt_snd)
  have hx : L.point D p y ∈ e.source := by
    refine ⟨D.sheet_center p,mem_chart_source B s,?_⟩
    change L.coord D p (L.point D p y) ∈ c.source
    rw [(L.inverse_near D p).self_of_nhds]
    exact mem_chart_source _ _
  have hv : ∀ᶠ z in 𝓝 (p,y), e (L.point D z.1 z.2) = g z := by
    filter_upwards [continuousAt_fst.eventually (L.inverse_near D p)] with z hz
    exact Prod.ext rfl (congrArg c (hz _))
  have htarget : g (p,y) ∈ e.target := hv.self_of_nhds ▸ e.map_source hx
  have he : ContMDiffAt 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B × L.Y.model) ∞ e.symm (g (p,y)) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (L.localChart_mem D p s y)) htarget
  apply (he.comp (p,y) hg).congr_of_eventuallyEq
  filter_upwards [hv,(L.point_continuous D).continuousAt.eventually (e.open_source.eventually_mem hx)]
    with z hz hz'
  exact (e.left_inv hz').symm.trans (congrArg e.symm hz)

/-- The horizontal leaf germ in one sheet through (p,y). -/
def leaf (p : R) (y : L.Y.carrier) (s : S) := L.point D (D.branch p s) y

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier] in
theorem leaf_unique {p q : R} {y z : L.Y.carrier}
    (he : L.point D p y = L.point D q z) :
    L.leaf D p y =ᶠ[𝓝 (D.π p)] L.leaf D q z := by
  have hs : D.π p = D.π q := congrArg (L.project D) he
  have hq : D.π p ∈ D.sheet q := by rw [hs]; exact D.sheet_center q
  obtain ⟨γ,hγ⟩ := D.compare (D.sheet_center p) hq
  have h₀ : D.move γ p = q := by
    have h := hγ.eq_of_nhds
    rw [Function.comp_apply,show D.branch p (D.π p) = p from D.center p,hs] at h
    exact h.trans (D.center q)
  have hy : monodromy L γ y = z := L.point_injective D q
    ((by rw [← h₀]; exact L.point_orbit D γ p y : L.point D q (monodromy L γ y) =
      L.point D p y).trans he)
  filter_upwards [hγ] with s hs'
  rw [leaf,leaf,← hs',← hy,Function.comp_apply,L.point_orbit D]

theorem leaf_smooth (p : R) (y : L.Y.carrier) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) ∞ (L.leaf D p y) (D.π p) :=
  (L.point_smooth D _).comp (D.π p) ((D.local_smooth p).prodMk (contMDiffAt_const (c := y)))

def path (x : L.Space D) := (L.onto D x).choose
def value (x : L.Space D) := (L.onto D x).choose_spec.choose


def horizontal (x : L.Space D) : B →ₗ[ℝ] B × L.Y.model :=
  (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model)
    (L.leaf D (L.path D x) (L.value D x)) (L.project D x)).toLinearMap

omit [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
theorem horizontal_point (p : R) (y : L.Y.carrier) (v : B) :
    L.horizontal D (L.point D p y) v =
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) (L.leaf D p y) (D.π p) v := by
  have he : L.point D p y = L.point D (L.path D (L.point D p y)) (L.value D (L.point D p y)) :=
    (L.onto D (L.point D p y)).choose_spec.choose_spec.symm
  exact DFunLike.congr_fun ((L.leaf_unique D he).mfderiv_eq
    (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B × L.Y.model))).symm v

theorem split (x : L.Space D) (v : B) :
    mfderiv 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B) (L.project D) x (L.horizontal D x v) = v := by
  obtain ⟨p,y,rfl⟩ := L.onto D x
  have hh : L.project D ∘ L.leaf D p y =ᶠ[𝓝 (D.π p)] id := D.right p
  have he := hh.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  have hm := (L.leaf_smooth D p y).mdifferentiableAt (by simp)
  have hp := (L.project_smooth D (L.leaf D p y (D.π p))).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hp hm,mfderiv_id] at he
  have hl : L.leaf D p y (D.π p) = L.point D p y :=
    congrArg (fun q => L.point D q y) (D.center p)
  rw [L.horizontal_point D]
  rw [hl] at he
  exact DFunLike.congr_fun he v

theorem parallel (p : R) (y : L.Y.carrier) (v : B) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) (fun q => L.point D q y) p v =
      L.horizontal D (L.point D p y) (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v) := by
  have h : (fun q => L.point D q y) =ᶠ[𝓝 p] L.leaf D p y ∘ D.π :=
    (L.point_near D p).mono fun _ h => h y
  have he := h.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B × L.Y.model))
  have hp : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p :=
    (D.smooth p).mdifferentiableAt (by simp)
  rw [he, mfderiv_comp _ ((L.leaf_smooth D p y).mdifferentiableAt (by simp)) hp]
  exact (L.horizontal_point D p y (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) D.π p v)).symm


variable [T2Space S] [SecondCountableTopology S] [Nonempty L.Y.carrier]

omit [D.ContinuousDeck] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier] [T2Space S] [SecondCountableTopology S] in
theorem project_surjective (hs : Function.Surjective D.π) : Function.Surjective (L.project D) := by
  intro s
  obtain ⟨p,rfl⟩ := hs s
  exact ⟨L.point D p (Classical.arbitrary _),rfl⟩

/-- The complex fiber bundle with the original orbit classes as total space. -/
def bundle (hs : Function.Surjective D.π) :
    ComplexFiberBundleOver B L.Y.model (L.Space D) S L.Y.carrier :=
  HolomorphicSubmersion.bundle (L.project D) (L.project_hol D)
    (L.project_surjective D hs) (L.project_smooth D) (by
      intro s
      obtain ⟨p,rfl⟩ := hs s
      exact ⟨D.sheet p,L.chart D p,D.sheet_center p,L.trivialization D p⟩)

open Graphs

def connection (hs : Function.Surjective D.π) : Horizontal (L.bundle D hs) where
  lift := L.horizontal D
  base := L.split D

open ComplexCoordinates Sections Products FlatCoordinates

omit [T2Space S] [SecondCountableTopology S] [Nonempty L.Y.carrier] in

/-- A horizontal leaf is constant in the fiber factor of any local chart
whose sheet contains the point, independently of the chosen representative. -/
theorem chart_horizontal (p : R) (r : S) (z : L.Y.carrier) {x : L.Space D}
    (hx : x ∈ (L.localChart D p r z).source) (v : B) :
    realD (B × L.Y.model) (B × L.Y.model) (L.localChart D p r z) x
      (L.horizontal D x v) =
      (realD B B (chartAt B r) (L.project D x) v,0) := by
  obtain ⟨q,y,rfl⟩ := L.onto D x
  let e := L.localChart D p r z
  let k := chartAt B r
  obtain ⟨γ,hγ⟩ := L.transition D (D.sheet_center q) (show D.π q ∈ D.sheet p from hx.1)
  let a := chartAt L.Y.model z (monodromy L γ y)
  let A := fun t : B => (t,a)
  have he : e ∘ L.leaf D q y =ᶠ[𝓝 (D.π q)] A ∘ k :=
    hγ.mono fun _ ht => congrArg (k.prod (chartAt L.Y.model z)) (ht y)
  have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k (D.π q) :=
    (mdifferentiable_chart (I := 𝓘(ℝ,B)) r).mdifferentiableAt hx.2.1
  have hA : HasFDerivAt A (ContinuousLinearMap.inl ℝ B L.Y.model) (k (D.π q)) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have ha : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B × L.Y.model) A (k (D.π q)) :=
    mdifferentiableAt_iff_differentiableAt.mpr hA.differentiableAt
  have h₀ : L.leaf D q y (D.π q) = L.point D q y :=
    congrArg (fun t => L.point D t y) (D.center q)
  have hf : ContMDiffAt 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B × L.Y.model) ∞ e
      (L.leaf D q y (D.π q)) := by
    rw [h₀]
    exact contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (L.localChart_mem D p r z)) hx
  have hd := realD_congr (D := B) (A := B × L.Y.model) he
  rw [realD_comp _ (hf.mdifferentiableAt (by simp))
    ((L.leaf_smooth D q y).mdifferentiableAt (by simp)), realD_comp _ ha hk,
    h₀, realD_model, hA.fderiv] at hd
  rw [L.horizontal_point D]
  exact DFunLike.congr_fun hd v


variable (hs : Function.Surjective D.π)

theorem constant_lifts : HasConstantLifts (L.connection D hs) := by
  intro r x hx
  obtain ⟨p,hp⟩ := L.chart_cover D x
  let y := L.coord D p x
  let c : AdaptedSmooth (L.bundle D hs) x r := {
    a := L.localChart D p r y
    mem := ⟨hp,hx,mem_chart_source _ _⟩
    «over» := fun _ h => ⟨h.2.1,rfl⟩
    forward := contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (L.localChart_mem D p r y))
    backward := contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (L.localChart_mem D p r y)) }
  exact ⟨c,fun _ h => L.chart_horizontal D p r y h⟩

/-- The actual smooth connection defined by the suspension. -/
def realConnection : RealConnection B L.Y.model (L.bundle D hs).f :=
  (L.constant_lifts D hs).connection

theorem horizontal_eq : realHorizontal (L.bundle D hs) (L.realConnection D hs) =
    L.connection D hs := rfl

theorem flat : FlatConnection (P := L.bundle D hs) (L.realConnection D hs) :=
  (L.constant_lifts D hs).flat
end NonlinearBKNMorphism.ChernLu.Normal.General.Representation
