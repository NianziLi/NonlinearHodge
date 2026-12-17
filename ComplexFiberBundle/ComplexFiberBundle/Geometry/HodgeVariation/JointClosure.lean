import ComplexFiberBundle.Geometry.HodgeVariation.SmoothGaugeRealization
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection
include hg hn in
theorem joint_orbit_zero (s : jointCycles P) (X : fields A)
    (hex : ∀ i z, z ∈ (j.e i).target →
      readValue C (C.coefficient P) (fixedOrbit A p X) i z = C.jointRead M s i z) :
    (jointGauges P).mkQ s = 0 := by
  obtain ⟨m,b,a,h₁,h₂⟩ := s.property
  have hs : s = cycleOf h₁ := Subtype.ext h₂
  subst s
  have hv : C.Reads P (fixedOrbit A p X) (writeJet M h₁) := by
    intro i z hz r
    have h := hex i z hz
    rw [readValue,dite_eq_left hz] at h
    change ((r (1,0)).1,(r (1,0)).2 - (r (1,0)).1.1 •
      ((2 * Complex.I)⁻¹ • C.coefficient P i z)) =
        ((m.v i z,C.τ.symm (b.val i z - m.v i z • M.A i z)),
          C.τ.symm (a.val i z)) at h
    obtain ⟨hpair,hψ⟩ := Prod.mk.inj h
    have hm := congrArg Prod.fst hpair
    have hB := congrArg Prod.snd hpair
    refine ⟨hm,?_,fun t => ?_⟩
    · exact (congrArg C.τ hB).trans (LinearEquiv.apply_symm_apply C.τ _)
    · have ht : (r (t,0)).2 =
          t • ((r (1,0)).2 - (r (1,0)).1.1 • ((2 * Complex.I)⁻¹ • C.coefficient P i z)) +
          star t • ((r (1,0)).1.1 • ((2 * Complex.I)⁻¹ • C.coefficient P i z)) :=
        C.orbit_form_axis hg hn X i z hz t
      change (r (1,0)).1.1 = m.v i z at hm
      change C.τ (r (t,0)).2 =
        t • a.val i z + star t • (m.v i z • higgsPart P i z)
      rw [ht,hψ,hm,map_add,map_smul,map_smul,LinearEquiv.apply_symm_apply,
        map_smul,map_smul]
      change _ + star t • (m.v i z • ((2 * Complex.I)⁻¹ •
        C.τ (C.τ.symm ((2 * Complex.I) • higgsPart P i z)))) = _
      rw [LinearEquiv.apply_symm_apply,inv_smul_smul₀
        (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero)]
  have hw : C.Reads P 0 (semiJet M 0) := by
    intro i z hz r
    change (0 : ℂ) = 0 ∧ C.τ 0 = (0 : L) - (0 : ℂ) • M.A i z ∧
      ∀ t : ℂ, C.τ 0 = t • (0 : L) + star t • ((0 : ℂ) • higgsPart P i z)
    simp
  have hp : PrincipalPullback (writeJet M h₁) (semiJet M 0) := by
    refine ⟨C.projected hg X.property,C.term hg X.property,fun i z hz => ?_⟩
    have he : fixedOrbit A p X - 0 = fixedOrbit A p X := sub_zero _
    obtain ⟨u,r,hu,hr,hp⟩ := C.pull_structure hg X.property hn hv hw he i z hz
    exact ⟨u,r,hu,hr,hp,C.pull_higgs hg X.property hn hv hw he i z hz⟩
  have hzero : readJet M (semiJet M 0) = 0 := by
    rw [semiJet,read_write]
    rfl
  rw [pullback_iff_frameIso M,← gauge_iff_frameIso M,read_write,hzero,
    ← sameClass_iff,map_zero] at hp
  exact hp

open MeasureTheory
variable {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a)
    (hf : ∀ (V : TangentField j) (r : FrameTerm D (fieldSymbol V)),
      ∃ X : fields A, ∀ i z, z ∈ (j.e i).target →
        C.field X.val i z = (V.v i z,C.τ.symm (r.val i z)))

/-- Smooth solvability of the infinitesimal orbit equation whenever
the right hand side has smooth joint coefficients. -/
def OrbitRegular (M : HitchinConnection P D) (p : FixedTensor ν (ℂ × Z) Z) (i : α → ι)
    (μ : ∀ a, Measure (W a)) (n : ℕ) : Prop :=
  ∀ (y : FullArray Z μ n) (s : jointCycles P),
    FullRows i y (C.jointRead M s) →
    y ∈ closure (C.smoothVelocities (P := P) p i μ n) →
      ∃ (X : fields A) (t : jointCycles P),
        FullRows i y (C.jointRead M t) ∧ ∀ k z, z ∈ (j.e k).target →
          readValue C (C.coefficient P) (fixedOrbit A p X) k z = C.jointRead M t k z

include hg hn hf hw hc in
theorem closure_iff_gauge [∀ a, Measure.IsOpenPosMeasure (μ a)]
    (hreg : C.OrbitRegular M p i μ n)
    (σ : jointCycles P →ₗ[ℂ] FullArray Z μ n)
    (hσ : ∀ s, FullRows i (σ s) (C.jointRead M s)) (s t : jointCycles P) :
    σ s - σ t ∈ closure (C.smoothVelocities (P := P) p i μ n) ↔
      (jointGauges P).mkQ s = (jointGauges P).mkQ t := by
  constructor
  · rw [← map_sub]
    intro h
    obtain ⟨X,u,hrow,he⟩ := hreg _ _ (hσ (s - t)) h
    rw [← sub_eq_zero,← map_sub]
    apply C.joint_orbit_zero hg hn M (s - t) X
    intro k z hz
    exact (he k z hz).trans (C.joint_read_of_rows M i hw hc hrow (hσ _) k z hz)
  · exact fun h => subset_closure (C.smooth_gauge hg hn M i hw hf σ hσ s t h)

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
