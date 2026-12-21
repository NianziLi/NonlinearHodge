import NonlinearBKNMorphism.Examples.Subfibrations.SphereRootPair
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactHarmonicExample
import NonlinearBKNMorphism.Geometry.Subfibrations.VaryingThetaDegree

/-!
# The nonvanishing in Remark 5.24

Take the identity immersion of a product with the projective line.
At the affine origin the lower root field vanishes and the upper
one is nonzero. A positive smooth change of length on a small open
set produces a nonzero tangential Higgs degree.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted

open Complex Filter Elliptic Translation DegreeChange Sections Graphs
open Graphs.Hamiltonian Coupling Coupling.Global
open scoped Topology Manifold ContDiff ComplexConjugate NonlinearBKNMorphism.Subexamples.Conic.Elliptic

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "C₁" => 𝓘(ℂ,ℂ)

set_option maxHeartbeats 1000000

open Subfibrations Subfibrations.ImmersedFamily Bochner Transgression MeasureTheory
open private differential_fst from NonlinearBKNMorphism.Examples.Morphisms.NoncompactTarget

local notation "J₀" => inducedJ targetBundle productConnection
local notation "θ₀" => realHiggs targetBundle higgs
local notation "A₀" => shiftedHorizontal targetBundle productConnection higgs conjugate smooth_conjugate
local notation "e₀" => verticalModel targetFiberMetric

theorem base_hermitian : Subfibrations.Hermitian (baseComplex ℂ Torus) baseArea := by
  refine ⟨baseArea_regular.1,?_,?_⟩
  · intro s v w
    let a : ℂ := v
    let b : ℂ := w
    change Examples.Square.areaForm ![I*a,I*b] = Examples.Square.areaForm ![a,b]
    rw [Examples.Square.areaForm_apply,Examples.Square.areaForm_apply]
    change (I*a).re*(I*b).im - (I*a).im*(I*b).re = a.re*b.im-a.im*b.re
    simp
    ring
  · intro z hz
    let a : ℂ := z.2
    have ha : a ≠ 0 := hz
    change 0 < Examples.Square.areaForm ![a,I*a]
    rw [Examples.Square.areaForm_apply]
    exact lt_of_lt_of_eq (pow_pos (norm_pos_iff.mpr ha) 2) (area_complex a).symm

/-- The immersion is the identity on the compact product. -/
def family : ImmersedFamily (J₀) (ℂ × ℂ) Target where
  u := id
  smooth := contMDiff_id
  surj := fun s => ⟨(s,OnePoint.infty),rfl⟩
  π _ := LinearMap.fst ℂ ℂ ℂ
  projection x v := (DFunLike.congr_fun (differential_fst x) v).symm
  onto _ a := ⟨(a,0),rfl⟩
  hol x v _ := by
    rw [mfderiv_id,target_inducedJ]
    rfl
  immersion _ _ _ h := by rw [mfderiv_id] at h; exact h

def lift : family.PureLift where
  lift _ := LinearMap.inl ℂ ℂ ℂ
  right _ _ := rfl
  smooth := by
    convert productConnection.smooth using 1
    funext p
    exact congrArg (fun z : ℂ => (⟨p.1, (show ℂ × ℂ from p.2) - (z,(0:ℂ))⟩ :
      TangentBundle R₂ Target)) (family.projection p.1 p.2)

local notation "K₀" => family.jet (θ₀) (A₀) (e₀)

def origin : Target := (0,↑(0:ℂ))

theorem shift_origin (b : ℂ) :
    shift (J₀) (θ₀) (A₀) origin b = verticalAt origin b := by
  erw [shift_eq,shifted_anti targetBundle productConnection higgs conjugate smooth_conjugate]
  apply Subtype.ext
  change ((0:ℂ),b*1) + ((0:ℂ),conj b * -(0^2)) = ((0:ℂ),b)
  simp

theorem projection_origin (b : ℂ) :
    ((K₀) origin).tangent.starProjection (((K₀) origin).K b) = ((K₀) origin).K b := by
  apply Submodule.starProjection_eq_self_iff.mpr
  apply (family.tangent_iff _ _ _ _ _).mpr
  refine ⟨(0,b),rfl,?_⟩
  have h : family.du origin (0,b) = ((0:ℂ),b) := by
    change mfderiv R₂ R₂ (id : Target → Target) origin (0,b) = _
    rw [mfderiv_id]
    rfl
  rw [h]
  change _ = family.inclusion (e₀) origin
    (((e₀) origin).toEuclidean (shift (J₀) (θ₀) (A₀) origin b))
  rw [shift_origin]
  exact (family.iota_coord (e₀) origin (verticalAt origin b)).symm

theorem pairing_origin (b : ℂ) :
    family.thetaPair (θ₀) (A₀) (e₀) origin b (I • b) = ‖b‖^2 := by
  rw [thetaPair,SplitCorrection.pair_apply,projection_origin,projection_origin]
  change symp (((e₀) origin).toEuclidean (shift (J₀) (θ₀) (A₀) origin b))
    (((e₀) origin).toEuclidean (shift (J₀) (θ₀) (A₀) origin (I • b))) = _
  rw [shift_origin,shift_origin,symp,Graphs.Hermitian.Model.isometric]
  rw [fiberHermitian_im]
  change targetForm origin ![(0,b),(0,I*b)] = ‖b‖^2
  rw [target_eval]
  change localFS 0 ![b,I*b] = ‖b‖^2
  rw [localFS_apply,show b.re * (I*b).im - b.im * (I*b).re = ‖b‖^2 from area_complex b]
  simp [fs]

theorem trace_origin {n : ℕ} (e : Target → Module.Basis (Fin n) ℂ (ℂ × ℂ)) :
    0 < family.thetaTrace (θ₀) (A₀) (e₀) e origin := by
  rw [thetaTrace_eq]
  simp_rw [pairing_origin]
  apply Finset.sum_pos'
  · intro i _
    exact sq_nonneg _
  obtain ⟨i,hi⟩ : ∃ i, family.π origin (e origin i) ≠ 0 := by
    by_contra! h
    have he : family.π origin = 0 := (e origin).ext fun i => h i
    exact one_ne_zero ((family.onto origin 1).elim fun a ha => ha.symm.trans
      (by rw [he]; rfl))
  exact ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hi) 2⟩

local notation "G₀" => lift.splitForm targetForm baseArea 1
theorem split_hermitian : Subfibrations.Hermitian (baseComplex (ℂ × ℂ) Target) (G₀) :=
  lift.hermitian_of_induces target_induces target_smooth_closed.1 base_hermitian zero_lt_one
local notation "d₀" => Module.finrank ℂ (ℂ × ℂ)

def thetaDegree (G : Subfibrations.TwoForm (ℂ × ℂ) Target)
    (hG : Subfibrations.Hermitian (baseComplex (ℂ × ℂ) Target) G) : ℝ :=
  ∫ x, family.thetaTrace (θ₀) (A₀) (e₀) (unitaryFrame G hG) x / (d₀ : ℝ)
    ∂wedgeVolume G hG

theorem remark524 :
    thetaDegree (G₀) split_hermitian = 0 ∧
    ∃ (r : Target → ℝ) (hr : ContMDiff R₂ 𝓘(ℝ,ℝ) ∞ r) (hp : ∀ x, 0 < r x),
      thetaDegree (Conformal.change (G₀) r) (Conformal.hermitian split_hermitian hr hp) ≠ 0 := by
  have hd : 1 < d₀ := by simp [Module.finrank_prod]
  exact ⟨thetaDegree_of_inclusion smooth_conjugate hamiltonian conjugate_pair target_induces
    target_smooth_closed.1 lift base_hermitian zero_lt_one,
    exists_metric_of_ne smooth_conjugate hamiltonian conjugate_pair target_induces
      target_smooth_closed.1 lift base_hermitian zero_lt_one hd origin (trace_origin _).ne'⟩

end NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted
