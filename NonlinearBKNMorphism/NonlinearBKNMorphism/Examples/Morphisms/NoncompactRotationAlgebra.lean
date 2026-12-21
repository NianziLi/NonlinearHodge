import NonlinearBKNMorphism.Examples.Morphisms.NoncompactRotation
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactBundles
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactDisk
import NonlinearBKNMorphism.Geometry.Correspondence.FieldGeometry

/-!
# Example 6.13 — the real rotation algebra

Translation coordinates identify every torus axis with a constant vector.
Hence the full real line of global rotation fields is preserved by the
Kähler horizontal lifts of the axes.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Translation VectorField Coupling.Global Graphs.Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

local notation "R" => 𝓘(ℝ, ℂ × ℂ)
local notation "X" => Source q h₀ h₁
local notation "π₀" => projection q h₀ h₁
local notation "Bun" => sourceBundle q h₀ h₁
local notation "H" => metricConnection q h₀ h₁
local notation "C" => rotationComoment q h₀ h₁

/-- The real line of global rotations in the space of total vector fields. -/
def rotationAlgebra : Submodule ℝ ((y : X) → TangentSpace R y) where
  carrier := {Z | ∃ t : ℝ, ∀ y, Z y = rotationField q h₀ h₁ t y}
  zero_mem' := ⟨0,fun y => ((rotation_linear q h₀ h₁ y).mk' _).map_zero.symm⟩
  add_mem' := by
    rintro Z W ⟨t,ht⟩ ⟨u,hu⟩
    refine ⟨t + u,fun y => ?_⟩
    exact (congrArg₂ (· + ·) (ht y) (hu y)).trans
      ((rotation_linear q h₀ h₁ y).map_add t u).symm
  smul_mem' := by
    rintro c Z ⟨t,ht⟩
    refine ⟨c • t,fun y => ?_⟩
    exact (congrArg (c • ·) (ht y)).trans
      ((rotation_linear q h₀ h₁ y).map_smul c t).symm

local notation "K" => rotationAlgebra q h₀ h₁

theorem mem_rotationAlgebra_iff (Z : (y : X) → TangentSpace R y) :
    Z ∈ K ↔ ∃ t : ℝ, ∀ y, Z y = rotationField q h₀ h₁ t y := Iff.rfl

private theorem rotation_pair_zero (x : X) (t u : ℝ) :
    omega q h₀ h₁ x ![rotationField q h₀ h₁ t x,rotationField q h₀ h₁ u x] = 0 :=
  (globalMu_equivariant q h₀ h₁ x t u).2.symm.trans
    (((globalMu_linear q h₀ h₁ x).mk' _).map_zero)

/-- Total reality follows from positivity on vertical vectors and the
isotropy of the abelian rotation line. -/
theorem rotationAlgebra_totallyReal (U : X → Prop) :
    ∀ Z ∈ K, ∀ W ∈ K, (∀ y, U y →
      W y = (Graphs.inducedJ Bun H).J y (Z y)) → ∀ y, U y → Z y = 0 := by
  rintro Z ⟨t,ht⟩ W ⟨u,hu⟩ he y hy
  have hz : rotationField q h₀ h₁ u y =
      (metricJ q h₀ h₁).J y (rotationField q h₀ h₁ t y) := by
    have e := he y hy
    rw [ht y,hu y] at e
    let v := fiberValue (P := Bun) C (rotationField q h₀ h₁ t) y ⟨t,rfl⟩
    exact e.trans (((Graphs.inducedJ Bun H).vertical y v).trans
      ((sourceJ q h₀ h₁).vertical y v).symm)
  rw [ht y]
  by_contra hn
  have hp := vertical_positive q h₀ h₁ y _ (rotation_vertical q h₀ h₁ t y) hn
  exact hp.ne' ((congrArg (fun w : ℂ × ℂ =>
    omega q h₀ h₁ y ![rotationField q h₀ h₁ t y,w]) hz.symm).trans
    (rotation_pair_zero q h₀ h₁ y t u))

/-- Horizontal transport of a constant infinitesimal rotation has zero
covariant derivative on the whole source. -/
theorem rotationAlgebra_parallel (r : Torus) :
    ∀ b Z, Z ∈ K → mlieBracket R (horizontalAxis H r b) Z ∈ K := by
  rintro b Z ⟨t,ht⟩
  have hZ : Z = rotationField q h₀ h₁ t := funext ht
  have hH : horizontalAxis H r b = kahlerLift q h₀ h₁ (fun _ => b) := by
    funext y
    unfold horizontalAxis
    rw [torus_baseAxis]
    rfl
  rw [hZ,hH]
  refine ⟨0,fun y => ?_⟩
  refine (rotation_preserves q h₀ h₁ (fun _ => b) (fun _ => t) y
    mdifferentiableAt_const mdifferentiableAt_const).trans ?_
  have e : speedDerivative (fun _ => b) (fun _ => t) (π₀ y) = 0 := by
    unfold speedDerivative
    rw [mfderiv_const]
    rfl
  exact congrArg (fun v => rotationField q h₀ h₁ v y) e

theorem rotationAlgebra_member (r : Torus) :
    ∀ Z ∈ K, FiberComoment.along π₀ Z r ∈ (C).space r := by
  rintro Z ⟨t,ht⟩
  exact ⟨t,funext fun x => (ht x.val).symm⟩

theorem rotationAlgebra_bracket_zero :
    ∀ Z ∈ K, ∀ W ∈ K, mlieBracket R Z W = 0 := by
  rintro Z ⟨t,ht⟩ W ⟨u,hu⟩
  rw [show Z = rotationField q h₀ h₁ t from funext ht,
    show W = rotationField q h₀ h₁ u from funext hu]
  funext y
  exact (globalMu_equivariant q h₀ h₁ y t u).1.trans
    ((rotation_linear q h₀ h₁ y).mk' _).map_zero

theorem rotationAlgebra_closed (r : Torus) :
    ∀ Z ∈ K, ∀ W ∈ K, FiberComoment.along π₀ (mlieBracket R Z W) r ∈ (C).space r := by
  intro Z hZ W hW
  rw [rotationAlgebra_bracket_zero q h₀ h₁ Z hZ W hW]
  exact ((C).space r).zero_mem

theorem rotationAlgebra_curvature (r : Torus) :
    ∀ a b, FiberComoment.along π₀ (curvatureAxis H r a b) r ∈ (C).space r := by
  intro a b
  have he : FiberComoment.along π₀ (curvatureAxis H r a b) r = 0 := by
    funext y
    have hy : π₀ y.val ∈ (chartAt ℂ r).source := y.property.symm ▸ mem_chart_source _ r
    exact metricConnection_curvature_zero q h₀ h₁ r y.val hy a b
  rw [he]
  exact ((C).space r).zero_mem

/-- Equivariance follows for any relative Kähler form on the source since
its restriction to this real line of fields is alternating. -/
theorem rotationAlgebra_equivariant (x : X) {g : FiberwiseKahlerMetric Bun} :
    ∀ Z (hZ : Z ∈ K) W (hW : W ∈ K),
      (C).μ x ⟨_,rotationAlgebra_closed q h₀ h₁ (π₀ x) Z hZ W hW⟩ =
      g.omegaRel.form x
        (fiberValue (P := Bun) C Z x (rotationAlgebra_member q h₀ h₁ (π₀ x) Z hZ))
        (fiberValue (P := Bun) C W x (rotationAlgebra_member q h₀ h₁ (π₀ x) W hW)) := by
  intro Z hZ W hW
  have he : (⟨_,rotationAlgebra_closed q h₀ h₁ (π₀ x) Z hZ W hW⟩ : (C).space (π₀ x)) = 0 := by
    apply Subtype.ext
    change FiberComoment.along π₀ (mlieBracket R Z W) (π₀ x) = 0
    rw [rotationAlgebra_bracket_zero q h₀ h₁ Z hZ W hW]
    rfl
  rw [he,map_zero]
  let A := fiberValue (P := Bun) C (rotationField q h₀ h₁ 1) x ⟨1,rfl⟩
  have hs (Y) (hY : Y ∈ K) :
      ∃ t : ℝ, fiberValue (P := Bun) C Y x
        (rotationAlgebra_member q h₀ h₁ (π₀ x) Y hY) = t • A := by
    obtain ⟨t,ht⟩ := (mem_rotationAlgebra_iff q h₀ h₁ Y).mp hY
    refine ⟨t,Subtype.ext ((ht x).trans ?_)⟩
    have hm := (rotation_linear q h₀ h₁ x).map_smul t 1
    rw [smul_eq_mul,mul_one] at hm
    exact hm
  obtain ⟨t,ht⟩ := hs Z hZ
  obtain ⟨u,hu⟩ := hs W hW
  rw [ht,hu,map_smul,map_smul,LinearMap.smul_apply,g.omegaRel.alternating,smul_zero,smul_zero]

end NonlinearBKNMorphism.GraphDegree.Noncompact
