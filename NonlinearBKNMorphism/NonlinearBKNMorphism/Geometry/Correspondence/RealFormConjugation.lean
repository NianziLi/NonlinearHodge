import NonlinearBKNMorphism.Geometry.Correspondence.FrameGenerators

/-!
# Conjugation in a totally real space of vertical fields

A smooth expansion of the Higgs field in real vertical sections gives
a globally defined conjugate field. The real part is unique on a whole
fiber by total reality, even when the evaluation of the frame at an
individual point has a kernel. This also places the generators in any
Hamiltonian space containing the given real fields.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

universe u v w z j

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


open scoped ComplexConjugate

set_option maxHeartbeats 1200000

abbrev FiberSections (P : ComplexFiberBundleOver B V X S Y) (s : S) :=
  (y : {x : X // P.f x = s}) → P.T10 y.val

/-- The part of metric adaptedness used in defining the conjugate.
Finite lists of sections suffice, without a basis requirement. -/
structure RealFormData (P : ComplexFiberBundleOver B V X S Y) (θ : AlmostHiggsField P) where
  k : ∀ s : S, Submodule ℝ (FiberSections P s)
  totallyReal : ∀ s, ∀ Z ∈ k s, Complex.I • Z ∈ k s → Z = 0
  patch : S → Opens S
  mem : ∀ s, s ∈ patch s
  rank : S → ℕ
  frame : ∀ i, Fin (rank i) → P.OnPreimage (patch i)
  section_mem : ∀ i j, P.IsSection (patch i) (frame i j)
  real_mem : ∀ i j s (hs : s ∈ patch i),
    (fun y : {x : X // P.f x = s} => frame i j y.val (y.property.symm ▸ hs)) ∈ k s
  coeff : ∀ i, Fin (rank i) → S → B →ₗ[ℂ] ℂ
  regular : ∀ i j s (b : B) r, r ∈ patch i → r ∈ (chartAt B s).source →
    ContMDiffAt IB 𝓘(ℝ,ℂ) ∞ (fun t => coeff i j t (baseAxis s b t)) r
  expansion : ∀ i y (hy : P.f y ∈ patch i) (b : B),
    θ.field y b = ∑ j, coeff i j (P.f y) b • frame i j y hy

namespace RealFormData

variable {θ : AlmostHiggsField P} (d : RealFormData P θ)

/-- The candidate real part in one frame along the entire fiber. -/
def part (i s : S) (hs : s ∈ d.patch i) (b : B) : FiberSections P s :=
  ∑ j, (d.coeff i j s b).re •
    (fun y : {x : X // P.f x = s} => d.frame i j y.val (y.property.symm ▸ hs))

theorem part_mem (i s : S) (hs : s ∈ d.patch i) (b : B) :
    d.part i s hs b ∈ d.k s :=
  (d.k s).sum_mem fun j _ => (d.k s).smul_mem _ (d.real_mem i j s hs)

private theorem scalar_split (a : ℂ) :
    (a.re : ℂ) - Complex.I * ((Complex.I * a).re : ℂ) = a := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem split (i s : S) (hs : s ∈ d.patch i) (b : B) :
    d.part i s hs b - Complex.I • d.part i s hs (Complex.I • b) =
      (fun y : {x : X // P.f x = s} => θ.field y.val b) := by
  funext y
  have hy : P.f y.val ∈ d.patch i := y.property.symm ▸ hs
  rw [d.expansion i y.val hy b]
  unfold part
  simp only [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [y.property,map_smul,smul_eq_mul,← Complex.coe_smul,← Complex.coe_smul,smul_smul,
    ← sub_smul,scalar_split]

/-- Frame independence follows from total reality on the space of
fields. No pointwise independence of their values is needed. -/
theorem part_unique (i j s : S) (hi : s ∈ d.patch i) (hj : s ∈ d.patch j) (b : B) :
    d.part i s hi b = d.part j s hj b := by
  have h := (d.split i s hi b).trans (d.split j s hj b).symm
  have he : d.part i s hi b - d.part j s hj b =
      Complex.I • (d.part i s hi (Complex.I • b) - d.part j s hj (Complex.I • b)) := by
    rw [smul_sub]
    rw [sub_eq_iff_eq_add.mp h]
    abel
  have hz := d.totallyReal s _
    ((d.k s).sub_mem (d.part_mem i s hi (Complex.I • b)) (d.part_mem j s hj (Complex.I • b)))
    (he ▸ (d.k s).sub_mem (d.part_mem i s hi b) (d.part_mem j s hj b))
  rw [hz,smul_zero] at he
  exact sub_eq_zero.mp he

private def column (y : X) (b : B) : P.T10 y :=
  ∑ j, -conj (d.coeff (P.f y) j (P.f y) b) • d.frame (P.f y) j y (d.mem (P.f y))

/-- Negative conjugation on the antiholomorphic tangent of the base. -/
def conjugate (y : X) : antiSpace B →ₗ[ℂ] P.T10 y where
  toFun a := d.column y (vr a.val)
  map_add' a b := by
    obtain ⟨v,rfl⟩ := baseBar_surjective a
    obtain ⟨w,rfl⟩ := baseBar_surjective b
    rw [← map_add]
    change d.column y (v+w) = d.column y v + d.column y w
    simp only [column,map_add,neg_add,add_smul,Finset.sum_add_distrib]
  map_smul' r a := by
    obtain ⟨v,rfl⟩ := baseBar_surjective a
    have e : r • baseBar v = baseBar (conj r • v) := by
      rw [map_smulₛₗ,starRingEnd_apply,starRingEnd_apply,star_star]
    rw [e]
    change d.column y (conj r • v) = r • d.column y v
    simp only [column,map_smul,smul_eq_mul,map_mul,starRingEnd_apply,star_star,
      Finset.smul_sum,smul_smul,mul_neg]

private theorem scalar_conjugate (a : ℂ) :
    -conj a = a - ((a.re : ℂ) + a.re) := by
  apply Complex.ext <;> simp

private theorem local_conjugate (i : S) (y : X) (hy : P.f y ∈ d.patch i) (b : B) :
    ∑ j, -conj (d.coeff i j (P.f y) b) • d.frame i j y hy =
      θ.field y b - (d.part i (P.f y) hy b ⟨y,rfl⟩ + d.part i (P.f y) hy b ⟨y,rfl⟩) := by
  rw [d.expansion i y hy b]
  unfold part
  simp only [Finset.sum_apply,Pi.smul_apply,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scalar_conjugate,sub_smul,add_smul,Complex.coe_smul]

theorem conjugate_at (y : X) (b : B) :
    d.conjugate y (baseBar b) = θ.field y b -
      (d.part (P.f y) (P.f y) (d.mem _) b ⟨y,rfl⟩ +
        d.part (P.f y) (P.f y) (d.mem _) b ⟨y,rfl⟩) :=
  d.local_conjugate (P.f y) y (d.mem _) b

theorem conjugate_expansion (i : S) (y : X) (hy : P.f y ∈ d.patch i) (b : B) :
    d.conjugate y (baseBar b) =
      ∑ j, -conj (d.coeff i j (P.f y) b) • d.frame i j y hy := by
  rw [d.conjugate_at,d.local_conjugate i y hy b,d.part_unique (P.f y) i (P.f y) (d.mem _) hy]

theorem frame_expansion : FrameExpansion P θ d.conjugate := by
  intro s
  exact ⟨d.patch s,d.mem s,d.rank s,d.frame s,d.section_mem s,d.coeff s,d.regular s,
    fun y hy b => ⟨d.expansion s y hy b,d.conjugate_expansion s y hy b⟩⟩

theorem smooth : SmoothConjugateField P d.conjugate := d.frame_expansion.smooth

theorem intrinsic_at (y : X) (b : B) :
    Hamiltonian.intrinsic θ d.conjugate y b = d.part (P.f y) (P.f y) (d.mem _) b ⟨y,rfl⟩ := by
  rw [Hamiltonian.intrinsic,d.conjugate_at]
  module

theorem intrinsic_mem (s : S) (b : B) :
    (fun y : {x : X // P.f x = s} => Hamiltonian.intrinsic θ d.conjugate y.val b) ∈ d.k s := by
  have e : (fun y : {x : X // P.f x = s} => Hamiltonian.intrinsic θ d.conjugate y.val b) =
      d.part s s (d.mem s) b := by
    funext y
    obtain ⟨y,rfl⟩ := y
    exact d.intrinsic_at y b
  rw [e]
  exact d.part_mem _ _ _ _

/-- For a comoment defined on the real fields one only needs the
inclusion of these fields in its domain. -/
theorem domain {m : FiberComoment B V P.f}
    (hm : ∀ s, ∀ Z ∈ d.k s,
      (fun y : {x : X // P.f x = s} => ((realVertical P y.val (Z y)).val : E)) ∈ m.space s) :
    FiberDomain θ d.conjugate m :=
  fun s b => hm s _ (d.intrinsic_mem s b)

/-- Uniqueness among all conjugate fields whose real generators are
in the prescribed real spaces. The comparison takes place on each
whole fiber. -/
theorem conjugate_unique {ψ : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y}
    (hψ : ∀ (s : S) (b : B),
      (fun y : {x : X // P.f x = s} => Hamiltonian.intrinsic θ ψ y.val b) ∈ d.k s) :
    ψ = d.conjugate := by
  have h (s : S) (b : B) :
      (fun y : {x : X // P.f x = s} => Hamiltonian.intrinsic θ ψ y.val b) =
        (fun y : {x : X // P.f x = s} => Hamiltonian.intrinsic θ d.conjugate y.val b) := by
    let R (φ : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y) (a : B) : FiberSections P s :=
      fun y => Hamiltonian.intrinsic θ φ y.val a
    have e : R ψ b - R d.conjugate b =
        Complex.I • (R ψ (Complex.I • b) - R d.conjugate (Complex.I • b)) := by
      funext y
      change Hamiltonian.intrinsic θ ψ y.val b - Hamiltonian.intrinsic θ d.conjugate y.val b =
        Complex.I • (Hamiltonian.intrinsic θ ψ y.val (Complex.I • b) -
          Hamiltonian.intrinsic θ d.conjugate y.val (Complex.I • b))
      have hv := (intrinsic_parts (θ := θ) (θbar := ψ) y.val b).1.symm.trans
        (intrinsic_parts (θ := θ) (θbar := d.conjugate) y.val b).1
      rw [smul_sub,sub_eq_iff_eq_add.mp hv]
      abel
    have hz := d.totallyReal s (R ψ (Complex.I • b) - R d.conjugate (Complex.I • b))
      ((d.k s).sub_mem (hψ _ _) (d.intrinsic_mem _ _))
      (by rw [← e]; exact (d.k s).sub_mem (hψ _ _) (d.intrinsic_mem _ _))
    rw [hz,smul_zero] at e
    exact sub_eq_zero.mp e
  funext y
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩ := baseBar_surjective a
  have he (v : B) : Hamiltonian.intrinsic θ ψ y v =
      Hamiltonian.intrinsic θ d.conjugate y v :=
    congrFun (h (P.f y) v) ⟨y,rfl⟩
  rw [(intrinsic_parts (θ := θ) (θbar := ψ) y b).2,
    (intrinsic_parts (θ := θ) (θbar := d.conjugate) y b).2,he,he]

theorem independent (d' : RealFormData P θ) (hk : ∀ s, d.k s = d'.k s) :
    d.conjugate = d'.conjugate :=
  d'.conjugate_unique (fun s b => by rw [← hk]; exact d.intrinsic_mem s b)

end RealFormData
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
