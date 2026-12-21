import NonlinearBKNMorphism.Examples.Subfibrations.SphereRootPair
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactTargetCharts
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-!
# Adapted product coordinates for the root fields

The saturated family uses the entire affine line in each of the two
fiber charts. Its coordinate functions recover the polynomial roots,
so the fields satisfy the relative bracket criterion.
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

open LocalField TopologicalSpace GeometricData
open Subexamples.MultiSection hiding productConnection D

def domain (s : Torus) : Opens (ℂ × ℂ) :=
  ⟨(baseDisk s).source ×ˢ Set.univ,(baseDisk s).open_source.prod isOpen_univ⟩

theorem target_univ (i : Sphere) (z : ℂ) : z ∈ (chartAt ℂ i).target := by
  induction i using OnePoint.rec with
  | infty => exact ⟨Set.mem_univ _,Set.mem_univ _⟩
  | coe t => exact Set.mem_univ _

def disks (s : Torus) : ChartFamily (ℂ × ℂ) Target (domain s) Sphere where
  p i := (baseDisk s).prod (chartAt ℂ i).symm
  mem i t h := ⟨h.1,target_univ i t.2⟩
  smooth i := by
    have hi : ContMDiffOn R₁ R₁ ∞ (chartAt ℂ i).symm (chartAt ℂ i).target :=
      contMDiffOn_chart_symm
    rw [modelWithCornersSelf_prod]
    have h := (baseDisk_forward s).prodMap hi
    rw [chartedSpaceSelf_prod] at h
    exact h
  smooth_inv i := by
    have hi : ContMDiffOn R₁ R₁ ∞ (chartAt ℂ i) (chartAt ℂ i).source :=
      contMDiffOn_chart
    rw [modelWithCornersSelf_prod]
    have h := (baseDisk_inverse s).prodMap hi
    rw [chartedSpaceSelf_prod] at h
    exact h

theorem read (s : Torus) (i : Sphere) (t : ℂ × ℂ) (ht : t ∈ domain s) (v : ℂ × ℂ) :
    let x := (disks s).p i t
    D (ℂ × ℂ) (ℂ × ℂ) ((disks s).p i).symm x v =
      (D ℂ ℂ (baseDisk s).symm x.1 v.1,D ℂ ℂ (chartAt ℂ i) x.2 v.2) := by
  let x := (disks s).p i t
  have h₁ := (baseDisk_inverse s).contMDiffAt
    ((baseDisk s).open_target.mem_nhds ((baseDisk s).map_source ht.1))
  have h₂ : ContMDiffAt R₁ R₁ ∞ (chartAt ℂ i) x.2 :=
    contMDiffOn_chart.contMDiffAt ((chartAt ℂ i).open_source.mem_nhds
      ((chartAt ℂ i).map_target (target_univ i t.2)))
  have hh : (mfderiv R₂ R₂ ((disks s).p i).symm x : ℂ × ℂ →L[ℝ] ℂ × ℂ) =
      (D ℂ ℂ (baseDisk s).symm x.1).prodMap (D ℂ ℂ (chartAt ℂ i) x.2) := by
    rw [modelWithCornersSelf_prod]
    have h := mfderiv_prodMap (p := x) (h₁.mdifferentiableAt (by simp))
      (h₂.mdifferentiableAt (by simp))
    rw [chartedSpaceSelf_prod] at h
    exact h
  exact DFunLike.congr_fun hh v

def coordinates (x : Target) :
    AdaptedCoordinates (P := targetBundle) productConnection x (domain x.1) Sphere where
  charts := disks x.1
  center := by
    refine ⟨x.2,(0,chartAt ℂ x.2 x.2),⟨baseDisk_mem _,Set.mem_univ _⟩,?_⟩
    exact Prod.ext (baseDisk_zero _) ((chartAt ℂ x.2).left_inv (mem_chart_source _ _))
  region := by
    rintro _ ⟨i,t,ht,rfl⟩
    exact (chartAt ℂ x.1).map_target ht.1.2
  saturated := by
    rintro _ ⟨i,t,ht,rfl⟩ y hy
    refine ⟨y.2,(t.1,chartAt ℂ y.2 y.2),⟨ht.1,Set.mem_univ _⟩,?_⟩
    exact Prod.ext hy.symm ((chartAt ℂ y.2).left_inv (mem_chart_source _ _))
  adapt i t ht := by
    have ha : axisCoord x.1 t.1 = t.1 :=
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := R₁) (x := x.1)) t.1
    exact ((chartAt ℂ x.1).right_inv ht.1.2).trans ((add_comm t.1 _).trans
      (congrArg (chartAt ℂ x.1 x.1 + ·) ha.symm))
  hol i t ht v := by
    have h₁ := (baseDisk_forward x.1).contMDiffAt ((baseDisk x.1).open_source.mem_nhds ht.1)
    have h₂ : ContMDiffAt R₁ R₁ ∞ (chartAt ℂ i).symm t.2 :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ i).open_target.mem_nhds (target_univ _ _))
    have hh : ContMDiffAt C₁ C₁ ∞ (chartAt ℂ i).symm t.2 :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ i).open_target.mem_nhds (target_univ _ _))
    have he : D (ℂ × ℂ) (ℂ × ℂ) ((disks x.1).p i) t =
        (D ℂ ℂ (baseDisk x.1) t.1).prodMap (D ℂ ℂ (chartAt ℂ i).symm t.2) := by
      unfold D
      rw [modelWithCornersSelf_prod]
      have h := mfderiv_prodMap (p := t) (h₁.mdifferentiableAt (by simp))
        (h₂.mdifferentiableAt (by simp))
      rw [chartedSpaceSelf_prod] at h
      exact h
    rw [he,target_inducedJ]
    refine Prod.ext ?_ ((Suspension.complex_iff _ (h₂.mdifferentiableAt (by simp))).mp
      (hh.mdifferentiableAt (by simp)) v)
    change D ℂ ℂ (baseDisk x.1) t.1 0 = I • D ℂ ℂ (baseDisk x.1) t.1 0
    rw [map_zero,smul_zero]

theorem horizontal (x : Target) :
    (coordinates x).charts.RelativeHol (lifts (P := targetBundle) productConnection x.1) := by
  intro a i t ht
  apply (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
  filter_upwards with z
  let v := (lifts (P := targetBundle) productConnection x.1) a ((disks x.1).p i (t.1,z))
  exact (congrArg Prod.snd (read x.1 i (t.1,z) ⟨ht.1,Set.mem_univ _⟩ v)).trans
    (map_zero (D ℂ ℂ (chartAt ℂ i) ((disks x.1).p i (t.1,z)).2))

def rotor (a : ℂ) (x : Target) : targetBundle.T10 x :=
  (verticalFrame x).symm (coeff x a (-conj a))

theorem rotor_eq (a : ℂ) (x : Target) :
    rotor a x = rotation x.1 a ⟨x,rfl⟩ := by
  apply (verticalFrame x).injective
  change coeff x a (-conj a) = velocity (parameter a x.2) (chartAt ℂ x.2 x.2)
  obtain ⟨s,y⟩ := x
  induction y using OnePoint.rec with
  | infty =>
    change a * -(0^2) + -conj a * 1 = velocity (-conj a) 0
    simp [velocity]
  | coe z =>
    change a * 1 + -conj a * -(z^2) = velocity a z
    simp [velocity]

theorem rotor_read (x : Target) (a z : ℂ) :
    let q := coordinates x
    q.fiberReading (fun y _ => rotor a y) 0 z =
      a * root q.index z + -conj a * opposite q.index z := by
  let q := coordinates x
  let i := q.index
  let t := (q.point.1,z)
  let y := (disks x.1).p i t
  have ht : t ∈ domain x.1 := ⟨q.mem.1,Set.mem_univ _⟩
  have hy : y.2 ∈ (chartAt ℂ i).source := (chartAt ℂ i).map_target (target_univ _ _)
  have he : chartAt ℂ i y.2 = z := (chartAt ℂ i).right_inv (target_univ _ _)
  refine (congrArg Prod.snd (read x.1 i t ht (0,coeff y a (-conj a)))).trans ?_
  exact (root_chart i y.2 hy a (-conj a)).trans
    (congrArg (fun w => a * root i w + -conj a * opposite i w) he)

theorem rotor_smooth (x : Target) (a : ℂ) :
    SmoothComplexAt ℂ ℂ (fun y => (rotor a y).val) x :=
  test_pair (fun _ => a) (fun _ => -conj a) x contMDiffAt_const contMDiffAt_const

theorem rotor_hol (x : Target) (a : ℂ) : targetBundle.FiberwiseHolomorphicAt (rotor a) x := by
  let q := coordinates x
  let R := fun (y : Target) (_ : ℂ) => rotor a y
  have hr : DifferentiableAt ℂ (q.fiberReading R 0) q.point.2 := by
    apply (((root_smooth q.index).1.differentiable (by simp) _).const_mul a |>.add
      (((root_smooth q.index).2.differentiable (by simp) _).const_mul (-conj a))).congr_of_eventuallyEq
    exact Eventually.of_forall (rotor_read x a)
  apply q.class_bracket (rotor_smooth x a) (u := 0) (v := 0) hr (hr.const_smul I).neg
  filter_upwards with z
  exact ⟨_,rfl,q.fiberReading_vec R 0 ⟨q.mem.1,Set.mem_univ _⟩⟩

end NonlinearBKNMorphism.GraphDegree.Noncompact.Twisted
