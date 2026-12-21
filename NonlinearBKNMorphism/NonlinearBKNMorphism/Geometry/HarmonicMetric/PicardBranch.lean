import NonlinearBKNMorphism.Geometry.HarmonicMetric.PoincareFactor
import NonlinearBKNMorphism.Examples.Sections.TorusCharts

/-!
# A local parameter at the branch of the family of degree-zero lines

Only one chart meets the chosen ramification point. The other charts
admit arbitrary holomorphic lifts of the map into the dual torus.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare
local notation "J" => 𝓘(ℂ,ℂ)

structure Branch (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  o : S
  U : S → Set S
  isOpen : ∀ i, IsOpen (U i)
  mem : ∀ s, s ∈ U s
  unique : ∀ i, o ∈ U i → i = o
  w : S → S → ℂ
  hol : ∀ i s, s ∈ U i → ContMDiffAt J J ∞ (w i) s
  agrees : ∀ i j s, s ∈ U i → s ∈ U j → w j s - w i s ∈ Square.lattice
  t : S → ℂ
  t_zero : t o = 0
  t_ne : ∀ s, s ∈ U o → s ≠ o → t s ≠ 0
  t_hol : ∀ s, s ∈ U o → ContMDiffAt J J ∞ t s
  good : ∀ s, s ∈ U o → t s ∈ Lattice.domain
  center : ∀ s, s ∈ U o → w o s = branch (t s)
  arc : ℂ → S
  arc_zero : arc 0 = o
  arc_inv : ∀ᶠ r in 𝓝 (0 : ℂ), arc r ∈ U o ∧ t (arc r) = r
  arc_hol : ContMDiffAt J J ∞ arc 0

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (B : Branch S)

theorem special : B.w B.o B.o = 0 := by
  rw [B.center B.o (B.mem B.o), B.t_zero, branch_zero]

theorem diff_constant (i j s : S) (hi : s ∈ B.U i) (hj : s ∈ B.U j) :
    ∀ᶠ x in 𝓝 s, B.w j x - B.w i x = B.w j s - B.w i s := by
  obtain ⟨V,hV,hv⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({(⟨_,B.agrees i j s hi hj⟩ : Square.lattice)} : Set Square.lattice))
  have h₀ : B.w j s - B.w i s ∈ V := show (⟨_, B.agrees i j s hi hj⟩ : Square.lattice)
      ∈ Subtype.val ⁻¹' V by rw [hv]; exact mem_singleton _
  filter_upwards [(B.isOpen i).eventually_mem hi, (B.isOpen j).eventually_mem hj,
    ((B.hol j s hj).continuousAt.sub (B.hol i s hi).continuousAt).eventually (hV.eventually_mem h₀)]
    with x hx hy he
  have h₁ : (⟨_, B.agrees i j x hx hy⟩ : Square.lattice) ∈ Subtype.val ⁻¹' V := he
  rw [hv] at h₁
  exact congrArg Subtype.val (mem_singleton_iff.mp h₁)

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
