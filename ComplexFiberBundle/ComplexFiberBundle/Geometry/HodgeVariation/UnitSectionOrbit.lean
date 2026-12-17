import ComplexFiberBundle.Geometry.HodgeVariation.AxisOrbitReading
import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionSobolev
import ComplexFiberBundle.Geometry.HodgeVariation.JetRows
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
open TensorJet FramedJet CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)

    (hb : b ∈ U) {φ : ι → ℂ → Z}
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)

variable (hn : Normal C R θ b φ)
open MeasureTheory
variable {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hn in
/-- One common neighborhood for the finite family of Hilbert coordinates.
The defect is read from a single actual infinitesimal principal pullback.
No projection onto a prescribed slice occurs in this statement. -/
theorem sobolev_orbit [T2Space Q] [CompactSpace S]
    (i : α → ι) (w : ∀ a, W a ⊆ (j.e (i a)).target)
    (l : α → ((ℂ × Z) × Z →L[ℂ] ℂ))
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ Y : Base m → JetSpace μ n, Y b = 0 ∧
      (∀ᶠ t in 𝓝 b, t ∈ U ∧ DifferentiableAt ℝ Y t ∧
        Rows i l (Y t) (fun k x => coord C R θ b k (t,x)) ∧
        ∀ a, ∀ z ∈ W a, UnitDomain C R b (i a) t z) ∧
      (∀ v, Rows i l (fderiv ℝ Y b v)
        (fun k x => (C.readJ R b v k x,readΦ C φ R θ b v k x))) ∧
      ∀ v, Rows i l (Complex.I • fderiv ℝ Y b v - fderiv ℝ Y b (Complex.I • v))
        (readValue C φ (orbitMap A R θ b ⟨orbitField K b v,induced h hb v⟩)) := by
  choose V hv ho ht hu y hy hy' using
    fun a => sobolev_chart C h hb (i a) hn (w a) ((l a).restrictScalars ℝ) (μ a) n
  let Y := fun t => WithLp.toLp 2 (fun a => y a t)
  have hY : ∀ᶠ t in 𝓝 b, t ∈ U ∧ DifferentiableAt ℝ Y t ∧
      Rows i l (Y t) (fun k x => coord C R θ b k (t,x)) ∧
      ∀ a, ∀ z ∈ W a, UnitDomain C R b (i a) t z := by
    have hall : ∀ᶠ t in 𝓝 b, ∀ a, t ∈ V a :=
      eventually_all.mpr (fun a => (ho a).eventually_mem (hv a))
    filter_upwards [hall,h.op.eventually_mem hb] with t ht' ht''
    exact ⟨ht'',(differentiableAt_piLp 2).mpr fun a => (hy a t (ht' a)).1,
      fun a => (hy a t (ht' a)).2,fun a z hz => (hu a t (ht' a) z hz).1⟩
  have hd : ∀ v, Rows i l (fderiv ℝ Y b v)
      (fun k x => (C.readJ R b v k x,readΦ C φ R θ b v k x)) := by
    intro v a r
    have ha := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y b) a).comp b
      hY.self_of_nhds.2.1.hasFDerivAt
    have he : fderiv ℝ Y b v a = fderiv ℝ (y a) b v :=
      DFunLike.congr_fun (ha.unique (hy a b (hv a)).1.hasFDerivAt) v
    rw [he]
    exact hy' a v r
  refine ⟨Y,?_,hY,hd,?_⟩
  · apply hY.self_of_nhds.2.2.1.zero
    intro a z hz
    filter_upwards [(j.e (i a)).open_target.eventually_mem (w a hz)] with x hx
    have hj : ∀ u, chartJ C R (i a) b x (chartJ C R (i a) b x u) = -u :=
      fun u => (laws h hb (C.mem _ _ hx) u).1
    simp [coord,logJ,logForm,factor_center hj]
  · intro v
    apply (hd v).defect (hd (Complex.I • v))
    intro a z hz
    filter_upwards [(j.e (i a)).open_target.eventually_mem (w a hz)] with x hx
    exact ⟨smooth_read C h hb (i a) hx hn v,
      smooth_read C h hb (i a) hx hn (Complex.I • v),
      read_defect C h hb (i a) hx hn v⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
