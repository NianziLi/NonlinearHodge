import NonlinearBKNMorphism.Examples.Subfibrations.SphereAxes
import NonlinearBKNMorphism.Examples.Subfibrations.NonzeroThetaDegree

/-!
# Metric-adapted real form for Remark 5.24

The two rotation fields define a totally real subspace of sections on
each fiber. Evaluation at the origin and infinity proves total reality.
The conjugate computed by the common real-form construction is exactly
the lower root field used in the degree calculation.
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

open AdaptedCoordinates Subfibrations.ImmersedFamily Bochner

def rotations (s : Torus) : ℂ →ₗ[ℝ] FiberSections targetBundle s where
  toFun := rotation s
  map_add' a b := by
    funext x
    change rotation s (a+b) x = rotation s a x + rotation s b x
    obtain ⟨y,rfl⟩ := x
    change rotation y.1 (a+b) ⟨y,rfl⟩ = rotation y.1 a ⟨y,rfl⟩ + rotation y.1 b ⟨y,rfl⟩
    rw [← rotor_eq,← rotor_eq,← rotor_eq]
    apply (verticalFrame y).injective
    rw [map_add]
    change coeff y (a+b) (-conj (a+b)) = coeff y a (-conj a) + coeff y b (-conj b)
    simp only [coeff,map_add]
    ring
  map_smul' r a := by
    funext x
    change rotation s (r • a) x = r • rotation s a x
    obtain ⟨y,rfl⟩ := x
    change rotation y.1 (r • a) ⟨y,rfl⟩ = r • rotation y.1 a ⟨y,rfl⟩
    rw [← rotor_eq,← rotor_eq,← Complex.coe_smul r (rotor a y)]
    apply (verticalFrame y).injective
    rw [map_smul]
    change coeff y (r • a) (-conj (r • a)) = (r : ℂ) * coeff y a (-conj a)
    simp only [coeff,Complex.real_smul,map_mul,conj_ofReal]
    ring

theorem total_reality (s : Torus) : ∀ Z ∈ (rotations s).range,
    I • Z ∈ (rotations s).range → Z = 0 := by
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  have he (y : Sphere) :
      velocity (parameter b y) (chartAt ℂ y y) = I * velocity (parameter a y) (chartAt ℂ y y) := by
    have h : rotation s b ⟨(s,y),rfl⟩ = I • rotation s a ⟨(s,y),rfl⟩ :=
      congrFun hb ⟨(s,y),rfl⟩
    have t := congrArg (verticalFrame (s,y)) h
    rw [map_smul] at t
    exact t
  have h₀ : velocity b 0 = I * velocity a 0 := he ↑(0:ℂ)
  have h₁ : velocity (-conj b) 0 = I * velocity (-conj a) 0 := he OnePoint.infty
  simp [velocity] at h₀ h₁
  rw [h₀,map_mul,conj_I] at h₁
  have hz : conj a = 0 := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination (norm := ring) - (1 / 2 : ℂ) * h₁
  have h : a = 0 := by simpa using congrArg (starRingEnd ℂ) hz
  rw [h,map_zero]

def normalization : Fin 2 → ℂ := ![(1:ℂ)/2,-I/2]

def multipliers : Fin 2 → ℂ := ![1,I]

theorem rotor_section (a : ℂ) :
    targetBundle.IsSection ⊤ (fun x _ => rotor a x) := by
  intro x _
  exact ⟨rotor a,rotor_smooth x a,rotor_hol x a,Set.univ,isOpen_univ,
    Set.mem_univ _,fun _ _ _ => rfl⟩

def realForm : RealFormData targetBundle higgs where
  k s := (rotations s).range
  totallyReal := total_reality
  patch _ := ⊤
  mem _ := trivial
  rank _ := 2
  frame _ i x _ := rotor (normalization i) x
  section_mem _ i := rotor_section (normalization i)
  real_mem _ i s _ := by
    refine ⟨normalization i,?_⟩
    funext y
    obtain ⟨x,rfl⟩ := y
    exact (rotor_eq _ x).symm
  coeff _ i _ := multipliers i • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  regular _ i s b r _ _ := by
    simp only [torus_baseAxis]
    exact contMDiffAt_const
  expansion _ x _ b := by
    rw [Fin.sum_univ_two]
    apply (verticalFrame x).injective
    rw [map_add,map_smul,map_smul]
    change b * root x.2 (chartAt ℂ x.2 x.2) =
      (1*b) * coeff x (1/2) (-conj (1/2)) + (I*b) * coeff x (-I/2) (-conj (-I/2))
    simp [coeff,map_ofNat]
    ring_nf
    simp [I_sq]
    ring

theorem real_conjugate : conjugate = realForm.conjugate := by
  apply realForm.conjugate_unique
  intro s b
  obtain ⟨X,Y,hx,_,he⟩ := conjugate_pair s b
  have h : (fun y : {x : Target // targetBundle.f x = s} =>
      Hamiltonian.intrinsic higgs conjugate y.val b) = X := by
    funext y
    rw [Hamiltonian.intrinsic,(he y).1,(he y).2]
    module
  rw [h]
  exact hx

theorem relative : RelativePair (P := targetBundle) productConnection higgs conjugate := by
  rw [real_conjugate]
  have ht := (relative_quotients_iff coordinates productConnection).mp horizontal
  exact realForm.relative ht.1 ht.2

theorem real_hamiltonian : realForm.IsHamiltonian targetFiberMetric productConnection := by
  intro s Z hZ
  obtain ⟨q,hq⟩ := (hamiltonian s Z hZ).extend
  let F := RealFiber.slice targetBundle targetFiberMetric productConnection s
  apply (F.mem_hamiltonians _).mpr
  have hu (y : Sphere) := (hq _ (F.projects y)).1.mdifferentiableAt (by simp)
  have hf (y : Sphere) : MDifferentiableAt R₁ R₂ F.incl y :=
    (F.smooth y).mdifferentiableAt (by simp)
  refine ⟨fun x => (realVertical targetBundle x.val (Z x)).property,
    q ∘ F.incl,fun y => (hu y).comp y (hf y),?_⟩
  intro y
  unfold D
  rw [mfderiv_comp y (hu y) (hf y)]
  ext v
  let u : verticalSpace ℂ ℂ targetBundle.f (F.incl y) :=
    ⟨D ℂ (ℂ × ℂ) F.incl y v,F.vertical targetBundle.smooth y v⟩
  let z := realVertical targetBundle (F.incl y) (Z (F.e y))
  exact ((hq _ (F.projects y)).2 u).trans (congrArg Neg.neg
    ((connectionTwo_induces targetFiberMetric productConnection).restricts (F.incl y) z u).symm)

/-- The deformed metric cannot arise from a pure lift even after
varying the positive scale and the Hermitian form on the base. -/
theorem nonsplit :
    ∃ (G : Subfibrations.TwoForm (ℂ × ℂ) Target)
      (hG : Subfibrations.Hermitian (baseComplex (ℂ × ℂ) Target) G),
      thetaDegree G hG ≠ 0 ∧
      ∀ (H : family.PureLift) {η : Subfibrations.TwoForm ℂ Torus},
        Subfibrations.Hermitian (baseComplex ℂ Torus) η → ∀ l : ℝ, 0 < l →
          G ≠ H.splitForm targetForm η l := by
  obtain ⟨r,hr,hp,hn⟩ := remark524.2
  refine ⟨_,Conformal.hermitian split_hermitian hr hp,hn,?_⟩
  intro H η hη l hl he
  have hz : thetaDegree (H.splitForm targetForm η l)
      (H.hermitian_of_induces target_induces target_smooth_closed.1 hη hl) = 0 :=
    thetaDegree_of_inclusion smooth_conjugate hamiltonian conjugate_pair target_induces
      target_smooth_closed.1 H hη hl
  have hcongr {A B : Subfibrations.TwoForm (ℂ × ℂ) Target}
      {hA : Subfibrations.Hermitian (baseComplex (ℂ × ℂ) Target) A}
      {hB : Subfibrations.Hermitian (baseComplex (ℂ × ℂ) Target) B}
      (heq : A = B) : thetaDegree A hA = thetaDegree B hB := by
    subst B
    rfl
  exact hn ((hcongr he).trans hz)

end NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted
