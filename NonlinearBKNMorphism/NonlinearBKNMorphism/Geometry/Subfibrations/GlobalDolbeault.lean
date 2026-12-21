import NonlinearBKNMorphism.Geometry.Subfibrations.IntrinsicDolbeault

/-!
The vertical partial connection on an arbitrary immersed family.
The source tangent vector is intrinsic. No particular chart of the
target is distinguished, since any two choices agree for every germ
differentiable in one frame.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Subfibrations

open Linearization Linearization.Curved Graphs
open NzLean.ComplexGeometry.AssociatedBundle

set_option maxHeartbeats 900000

universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {T : Type t} [TopologicalSpace T] [ChartedSpace E T]
    {D : QuotientDbar P}

local notation "IE" => 𝓘(ℝ,E)

namespace ImmersedFamily

variable {F : ImmersedFamily (dolbeaultJ P D) E T}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    [IsScalarTower ℝ ℂ G]

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [IsScalarTower ℝ ℂ R]

local notation "IR" => 𝓘(ℝ,R)


variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
    [IsScalarTower ℝ ℂ H]

open NonlinearHodge.PaperGeometry.LocalDolbeault

variable (F) (C : ProductChart P G)

variable (L : ProductChart P H)

section
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 T]
  (hu : ∀ t v, F.du t (Complex.I • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))

include hu

/-- Differentiability and the value of the operator agree in any two
frames, including frames with different model spaces. -/
theorem chartDbar_change {x : T} (hc : F.u x ∈ C.c.source) (hl : F.u x ∈ L.c.source)
    {Z : ∀ t, P.T10 (F.u t)} (hZ : MDifferentiableAt IE 𝓘(ℝ,G) (F.readAlong C Z) x) :
    MDifferentiableAt IE 𝓘(ℝ,H) (F.readAlong L Z) x ∧
    ∀ v, F.chartDbar L x hl Z v = F.chartDbar C x hc Z v := by
  obtain ⟨a,ha⟩ := F.family_chart x
  obtain ⟨y,hy,rfl⟩ : ∃ y, y ∈ a.c.target ∧ a.c.symm y = x :=
    ⟨a.c x,a.c.map_source ha,a.c.left_inv ha⟩
  have hc' : y ∈ a.domain C := ⟨hy,hc⟩
  have hl' : y ∈ a.domain L := ⟨hy,hl⟩
  have hd := (a.diff_iff C hy Z).mpr hZ
  have he := (a.diff_iff L hy Z).mp (a.change_differentiable C L hc' hl' hd)
  refine ⟨he,fun v => ?_⟩
  obtain ⟨w,rfl⟩ := (a.left hy).surjective v
  exact (a.source_eq L hl' he w).symm.trans
    ((a.target_eq C L hu hc' hl' hd w).trans (a.source_eq C hc' hZ w))

/-- Invariance on every differentiable germ, tested in a single product
chart at the image point. -/
theorem chartDbar_preserves [FiniteDimensional ℝ G]
    {x : T} (hc : F.u x ∈ C.c.source)
    {Z : ∀ t, P.T10 (F.u t)} (hd : MDifferentiableAt IE 𝓘(ℝ,G) (F.readAlong C Z) x)
    (hZ : ∀ᶠ t in 𝓝 x, Z t ∈ F.tangent10 t) (v : E) :
    F.chartDbar C x hc Z v ∈ F.tangent10 x := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨a,ha⟩ := F.family_chart x
  obtain ⟨y,hy,rfl⟩ : ∃ y, y ∈ a.c.target ∧ a.c.symm y = x :=
    ⟨a.c x,a.c.map_source ha,a.c.left_inv ha⟩
  have hc' : y ∈ a.domain C := ⟨hy,hc⟩
  obtain ⟨w,rfl⟩ := (a.left hy).surjective v
  rw [← a.source_eq C hc' hd]
  exact a.preserves C hu hc' Z ((a.diff_iff C hy Z).mpr hd) hZ w

end

variable (cover : ∀ x, ∃ C : ProductChart P G, F.u x ∈ C.c.source)

/-- The pulled-back vertical Dolbeault operator. Its value on
differentiable germs is independent of the covering charts. -/
def pullDbar (Z : ∀ t, P.T10 (F.u t)) (x : T) (v : E) : P.T10 (F.u x) :=
  F.chartDbar (cover x).choose x (cover x).choose_spec Z v

section
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 T]
  (hu : ∀ t v, F.du t (Complex.I • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))

include hu

theorem pullDbar_eq {x : T} (hl : F.u x ∈ L.c.source)
    {Z : ∀ t, P.T10 (F.u t)} (hd : MDifferentiableAt IE 𝓘(ℝ,H) (F.readAlong L Z) x)
    (v : E) : F.pullDbar cover Z x v = F.chartDbar L x hl Z v :=
  (F.chartDbar_change L (cover x).choose hu hl (cover x).choose_spec hd).2 v

/-- Lemma 5.11, the invariant subbundle assertion. It suffices to test
differentiability in any one adapted frame, with no integrability
assumption on the ambient Dolbeault operator. -/
theorem pullDbar_preserves [FiniteDimensional ℝ H]
    {x : T} (hl : F.u x ∈ L.c.source)
    {Z : ∀ t, P.T10 (F.u t)} (hd : MDifferentiableAt IE 𝓘(ℝ,H) (F.readAlong L Z) x)
    (hZ : ∀ᶠ t in 𝓝 x, Z t ∈ F.tangent10 t) (v : E) :
    F.pullDbar cover Z x v ∈ F.tangent10 x := by
  rw [F.pullDbar_eq L cover hu hl hd]
  exact F.chartDbar_preserves L hu hl hd hZ v

omit [IsScalarTower ℝ ℂ R] in
theorem FamilyChart.pullDbar_eq (a : F.FamilyChart R) {y : R} (hy : y ∈ a.domain L)
    {Z : ∀ t, P.T10 (F.u t)} (hZ : DifferentiableAt ℝ (a.readSection L Z) y) (w : R) :
    a.dbar L hy Z w = F.pullDbar cover Z (a.c.symm y) (a.back y w) := by
  have hd := (a.diff_iff L hy.1 Z).mp hZ
  exact (a.source_eq L hy hd w).trans (F.pullDbar_eq L cover hu hy.2 hd _).symm

end

namespace SourceChart
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    {T' : Type t} [TopologicalSpace T'] [ChartedSpace (B × W) T']
    {F' : ImmersedFamily (dolbeaultJ P D) (B × W) T'}

/-- The original product-model calculation is a special case of the
intrinsic formula. -/
def toFamilyChart (a : F'.SourceChart) : F'.FamilyChart (B × W) :=
  ⟨ContinuousLinearMap.fst ℂ B W,a.s,a.c,a.forward,a.inverse,a.maps,a.projects,a.cr⟩

theorem pullDbar_eq [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T']
    (a : F'.SourceChart)
    (atlas : ∀ t, ∃ C : ProductChart P G, F'.u t ∈ C.c.source)
    (hu : ∀ t v, F'.du t (Complex.I • v) = (dolbeaultJ P D).J (F'.u t) (F'.du t v))
    {y : B × W} (hy : y ∈ a.domain L)
    {Z : ∀ t, P.T10 (F'.u t)} (hZ : DifferentiableAt ℝ (a.readSection L Z) y) (w : B × W) :
    a.dbar L hy Z w = F'.pullDbar atlas Z (a.c.symm y) (a.back y w) :=
  FamilyChart.pullDbar_eq F' L atlas hu a.toFamilyChart hy hZ w

end SourceChart
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
