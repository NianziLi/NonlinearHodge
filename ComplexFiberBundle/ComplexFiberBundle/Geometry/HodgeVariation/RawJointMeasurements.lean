import ComplexFiberBundle.Geometry.HodgeVariation.JointReadDecay
import ComplexFiberBundle.Geometry.HodgeVariation.JointSmoothError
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
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
open CompactJet MeasureTheory
variable (C : Coordinates A H e D) (M : HitchinConnection P D)


open LinearizedHodge SmoothKernel
open private chartSmooth from ComplexFiberBundle.Geometry.HodgeVariation.LinearJointMeasurements


def tripleRead (x : (baseForms j) × Bar J × Hol J) : ι → ℂ → (ℂ × Z) × Z :=
  C.rawRead M (baseRead x.1) x.2.1 x.2.2

theorem smooth_tripleRead (x : (baseForms j) × Bar J × Hol J)
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (C.tripleRead M x i) z := by
  have hm := (baseRead x.1).smooth i z hz
  have h (l : L →ₗ[ℂ] ℂ) :
      ContDiffAt ℝ ∞ (fun w => l (x.2.1.val i w - (baseRead x.1).v i w • M.A i w)) z := by
    simp only [map_sub,map_smul,smul_eq_mul]
    exact (x.2.1.property.2.1 i z hz l).sub (hm.mul (M.smooth i z hz l))
  exact (hm.prodMk (chartSmooth C h)).prodMk (chartSmooth C (x.2.2.property.2.1 i z hz))

omit [FiniteDimensional ℂ Z] in
theorem tripleRead_defect (s t : ((baseForms j) × Bar J × Hol J)) (c : ℂ) (i : ι) (z : ℂ) :
    C.tripleRead M (c • s - t) i z = c • C.tripleRead M s i z - C.tripleRead M t i z := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change C.τ.symm ((c • s.2.1.val i z - t.2.1.val i z) -
      (c * s.1.val i z - t.1.val i z) • M.A i z) =
      c • C.τ.symm (s.2.1.val i z - s.1.val i z • M.A i z) -
        C.τ.symm (t.2.1.val i z - t.1.val i z • M.A i z)
    rw [sub_smul, mul_smul, ← map_smul, ← map_sub, smul_sub]
    congr 1
    abel
  · change C.τ.symm (c • s.2.2.val i z - t.2.2.val i z) =
      c • C.τ.symm (s.2.2.val i z) - C.τ.symm (t.2.2.val i z)
    rw [map_sub,map_smul]

private theorem tripleRow {V : Set ℂ} [CompactSpace V] (i : ι)
    (hw : V ⊆ (j.e i).target) (p : (ℂ × Z) × Z →L[ℂ] ℂ)
    (d : List ℂ) (μ : Measure V) [IsFiniteMeasure μ] :
    ∃ R : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] Lp ℂ 2 μ, ∀ s,
      ∀ᵐ z : V ∂μ, R s z = spatial d (fun w => p (C.tripleRead M s i w)) z.val := by
  let a := fun (s : ((baseForms j) × Bar J × Hol J)) (w : ℂ) => p (C.tripleRead M s i w)
  have hp : ContDiff ℝ ∞ p := p.contDiff.restrict_scalars ℝ
  have ha (s : ((baseForms j) × Bar J × Hol J)) (w : ℂ) (h : w ∈ (j.e i).target) :
      ContDiffAt ℝ ∞ (a s) w :=
    hp.contDiffAt.comp w (C.smooth_tripleRead M s i h)
  have hd (s : ((baseForms j) × Bar J × Hol J)) (z : V) :
      ∀ᶠ w in 𝓝 z.val, ContDiffAt ℝ ∞ (a s) w :=
    ((j.e i).open_target.eventually_mem (hw z.property)).mono (ha s)
  let R (s : ((baseForms j) × Bar J × Hol J)) : ContinuousMap V ℂ :=
    ⟨fun z => spatial d (a s) z.val, continuous_iff_continuousAt.mpr fun z =>
      (spatial_smooth (ha s _ (hw z.property)) d).continuousAt.comp
        continuous_subtype_val.continuousAt⟩
  have hdef (s t : ((baseForms j) × Bar J × Hol J)) (c : ℂ) : R (c • s - t) = c • R s - R t := by
    ext z
    have he : a (c • s - t) =ᶠ[𝓝 z.val] fun w => c • a s w - a t w := by
      apply Eventually.of_forall
      intro w
      dsimp only [a]
      rw [C.tripleRead_defect,map_sub,map_smul]
    exact (spatial_congr he d).trans (spatial_defect (hd s z) (hd t z) d c)
  have h0 : R 0 = 0 := by simpa using hdef 0 0 1
  have hsub (s t : ((baseForms j) × Bar J × Hol J)) : R (s - t) = R s - R t := by
    simpa using hdef s t 1
  let Rl : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] ContinuousMap V ℂ :=
    { toFun := R
      map_add' := by
        intro s t
        exact sub_eq_iff_eq_add.mp (by rw [← hsub,add_sub_cancel_right])
      map_smul' := by
        intro c s
        simpa [h0] using hdef s 0 c }
  exact ⟨(ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp Rl,
    fun s => ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (R s)⟩

/-- Simultaneous measurement of all scalar components and all directional
derivatives through order n on the chosen compact chart subsets. -/
theorem tripleReading {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ R : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ n, ∀ s,
      FullRows i (R s) (C.tripleRead M s) := by
  choose R hR using fun (a : α × Component Z) (r : Index n) =>
    C.tripleRow M (i a.1) (hw a.1) (projection Z a.2) (dirs r) (μ a.1)
  refine ⟨{ toFun := fun s => WithLp.toLp 2 (fun a => WithLp.toLp 2 (fun r => R a r s))
            map_add' := ?_
            map_smul' := ?_ },fun s a r => hR a r s⟩
  · intro s t
    ext1 a
    ext1 r
    exact map_add (R a r) s t
  · intro c s
    ext1 a
    ext1 r
    exact map_smul (R a r) c s


theorem rawReading {α : Type*} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (μ : ∀ a, Measure (W a)) [∀ a, IsFiniteMeasure (μ a)] (n : ℕ) :
    ∃ T : ((baseForms j) × Bar J × Hol J) →ₗ[ℂ] FullArray Z μ n, ∀ m b p,
      FullRows i (T (baseForm m,b,p)) (C.rawRead M m b p) := by
  obtain ⟨T,hT⟩ := C.tripleReading M i hw μ n
  exact ⟨T,fun m b p => hT (baseForm m,b,p)⟩

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
