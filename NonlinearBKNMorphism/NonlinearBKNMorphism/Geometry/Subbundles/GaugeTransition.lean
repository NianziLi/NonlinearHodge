import NonlinearBKNMorphism.Geometry.Subbundles.GaugeCoordinates
import Mathlib.Tactic.Module

/-!
# From unitary change of frame to adapted gauge invariance

In an orthogonal splitting the derivative term is block diagonal.
The (1,0) projection recovers the pointwise transformation used for the
two defect densities and the trace of the projected Higgs field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Complex Matrix Coupling.Global
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem part_skew (a : Mat U V) : part (skew a) (skew (I • a)) = a := by
  rw [part, skew_I, smul_smul, I_mul_I, neg_one_smul, skew]
  module

omit [DecidableEq U] [DecidableEq V] in
private theorem part_blocks (g : Matrix U U ℂ) (h : Matrix V V ℂ) (c d : Mat U V)
    (r r' : Matrix U U ℂ) (s s' : Matrix V V ℂ) :
    part ((blocks g h)ᴴ * c * blocks g h + (blocks g h)ᴴ * blocks r s)
      ((blocks g h)ᴴ * d * blocks g h + (blocks g h)ᴴ * blocks r' s') =
      (blocks g h)ᴴ * part c d * blocks g h +
      blocks ((2 : ℂ)⁻¹ • (gᴴ * r - I • (gᴴ * r'))) ((2 : ℂ)⁻¹ • (hᴴ * s - I • (hᴴ * s'))) := by
  have hd (a : Matrix U U ℂ) (b : Matrix V V ℂ) :
      (blocks g h)ᴴ * blocks a b = blocks (gᴴ * a) (hᴴ * b) := by
    simp [blocks, fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [hd, hd, part, part]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  have e : blocks ((2 : ℂ)⁻¹ • (gᴴ * r - I • (gᴴ * r')))
      ((2 : ℂ)⁻¹ • (hᴴ * s - I • (hᴴ * s'))) =
      (2 : ℂ)⁻¹ • (blocks (gᴴ * r) (hᴴ * s) - I • blocks (gᴴ * r') (hᴴ * s')) := by
    ext i j
    cases i <;> cases j <;> simp [blocks]
  rw [e]
  module

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]

/-- Entrywise derivative of a change of frame. -/
def matrixD {J : Type*} (g : S → Matrix J J ℂ) (x : S) (v : B) : Matrix J J ℂ :=
  Matrix.of fun i j => D B ℂ (fun y => g y i j) x v

omit [IsScalarTower ℝ ℂ B] in
/-- The standard real gauge law with the derivative of the transition
matrices, before taking types. The transition is unitary at the point. -/
theorem change_of_unitary (a t a' t' : Form B U V) (x : S)
    (g : S → Matrix U U ℂ) (h : S → Matrix V V ℂ)
    (hg : g x * (g x)ᴴ = 1) (hh : h x * (h x)ᴴ = 1)
    (hA : ∀ v, skew (a' v) =
      (blocks (g x) (h x))ᴴ * skew (a v) * blocks (g x) (h x) +
      (blocks (g x) (h x))ᴴ * blocks
        (matrixD g x v) (matrixD h x v))
    (hT : ∀ v, t' v = (blocks (g x) (h x))ᴴ * t v * blocks (g x) (h x)) (v : B) :
    Change (a v) (t v) (a' v) (t' v) := by
  have e := congrArg₂ part (hA v) (hA (I • v))
  rw [part_blocks, map_smul, map_smul, part_skew, part_skew] at e
  exact ⟨g x,h x,_,_,hg,hh,e,hT v⟩

variable [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Construction of gauge data from regularity in one centered chart at
each point and the ordinary transformation laws of the connection and
the endomorphism-valued Higgs field. -/
def Gauges.of_local {J : Type*} (P : J → Set S) (ho : ∀ i, IsOpen (P i))
    (hc : ∀ x, ∃ i, x ∈ P i) (A T : J → S → Form B U V)
    (ha : ∀ i x, x ∈ P i → CenteredAt (fun y => (A i y).restrictScalars ℝ) x)
    (ht : ∀ i x, x ∈ P i → CenteredAt (fun y => (T i y).restrictScalars ℝ) x)
    (law : ∀ i j x, x ∈ P i → x ∈ P j →
      ∃ (g : S → Matrix U U ℂ) (h : S → Matrix V V ℂ),
        g x * (g x)ᴴ = 1 ∧ h x * (h x)ᴴ = 1 ∧
        (∀ v, skew (A j x v) =
          (blocks (g x) (h x))ᴴ * skew (A i x v) * blocks (g x) (h x) +
          (blocks (g x) (h x))ᴴ * blocks (matrixD g x v) (matrixD h x v)) ∧
        (∀ v, T j x v = (blocks (g x) (h x))ᴴ * T i x v * blocks (g x) (h x))) :
    Gauges B S U V where
  index := J
  patch := P
  isOpen := ho
  cover := hc
  A := A
  T := T
  smoothA i x hx := (regularAt_iff _ _).mpr (ha i x hx)
  smoothT i x hx := (regularAt_iff _ _).mpr (ht i x hx)
  change i j x hi hj := by
    obtain ⟨g,h,hg,hh,hA,hT⟩ := law i j x hi hj
    exact change_of_unitary _ _ _ _ x g h hg hh hA hT

end NonlinearBKNMorphism.Subbundles.Adapted
