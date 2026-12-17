import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

lemma lp_compact {S : Set ℂ} {f : ℂ → ℂ}
    (hs : IsCompact S) (hf : ContinuousOn f S) :
    MemLp f 2 (volume.restrict S) := by
  let _ : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hs.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hs.measurableSet) C
    ((ae_restrict_mem hs.measurableSet).mono fun z hz => hC z hz)

lemma lp_subset {S T : Set ℂ} {f : ℂ → ℂ}
    (h : MemLp f 2 (volume.restrict T)) (hst : S ⊆ T) :
    lpNorm f 2 (volume.restrict S) ≤ lpNorm f 2 (volume.restrict T) := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hst))

lemma lp_union {S T : Set ℂ} {f : ℂ → ℂ}
    (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp f 2 (volume.restrict T)) :
    lpNorm f 2 (volume.restrict (S ∪ T)) ≤
      lpNorm f 2 (volume.restrict S) + lpNorm f 2 (volume.restrict T) := by
  have he (K : Set ℂ) (hK : MeasurableSet K) :
      lpNorm f 2 (volume.restrict K) = lpNorm (K.indicator f) 2 volume := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  have hi : (S ∪ T).indicator f = S.indicator f + (T \ S).indicator f := by
    funext z
    by_cases h : z ∈ S
    · simp [h]
    · by_cases ht' : z ∈ T <;> simp [h,ht']
  have h₀ : MemLp (S.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hf
  have h₁ : lpNorm f 2 (volume.restrict (T \ S)) ≤ lpNorm f 2 (volume.restrict T) :=
    lp_subset hg sdiff_subset
  rw [he _ (hs.union ht),hi,he _ hs]
  rw [he _ (ht.diff hs)] at h₁
  exact (lpNorm_add_le h₀ (by norm_num)).trans (add_le_add le_rfl h₁)

/-- Uniform local L² control for a family on neighborhoods implies
one bound on each compact subset. -/
theorem lp_compact_bound {α : Type*} {U D : Set ℂ} (f : α → ℂ → ℂ)
    (hf : ∀ n, ContinuousOn (f n) U) (hD : IsCompact D)
    (h : ∀ z ∈ D, ∃ K ∈ 𝓝 z, IsCompact K ∧ K ⊆ U ∧
      ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict K) ≤ C) :
    ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict D) ≤ C := by
  let p := fun S : Set ℂ => ∃ K, S ⊆ K ∧ IsCompact K ∧ K ⊆ U ∧
    ∃ C : ℝ, ∀ n, lpNorm (f n) 2 (volume.restrict K) ≤ C
  have hp : p D := by
    refine hD.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,isCompact_empty,empty_subset _,0,fun _ => by simp⟩
    · rintro S T hs ⟨K,hK,hk⟩
      exact ⟨K,hs.trans hK,hk⟩
    · rintro S T ⟨K,hK,hk,hu,C,hC⟩ ⟨L,hL,hl,hv,E,hE⟩
      refine ⟨K ∪ L,union_subset_union hK hL,hk.union hl,union_subset hu hv,C+E,fun n => ?_⟩
      exact (lp_union hk.measurableSet hl.measurableSet
        (lp_compact hk ((hf n).mono hu)) (lp_compact hl ((hf n).mono hv))).trans
        (add_le_add (hC n) (hE n))
    · intro z hz
      obtain ⟨K,hK,hk⟩ := h z hz
      exact ⟨K,mem_nhdsWithin_of_mem_nhds hK,K,Subset.rfl,hk⟩
  obtain ⟨K,hK,hk,hu,C,hC⟩ := hp
  exact ⟨C,fun n => (lp_subset (lp_compact hk ((hf n).mono hu)) hK).trans (hC n)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end

noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData


def flatSections (P : HiggsData J) : Submodule ℂ (Sec J) where
  carrier := {s | ∀ i z, z ∈ (j.e i).target →
    DbarAt (s.val i) z 0 ∧ ⁅higgsPart P i z,s.val i z⁆ = 0}
  zero_mem' := by
    intro i z _
    exact ⟨DbarAt.zero z,lie_zero _⟩
  add_mem' := by
    intro x y hx hy i z hz
    obtain ⟨dx,bx⟩ := hx i z hz
    obtain ⟨dy,by'⟩ := hy i z hz
    have hd := DbarAt.add dx dy
    rw [zero_add] at hd
    refine ⟨hd,?_⟩
    change ⁅higgsPart P i z,x.val i z + y.val i z⁆ = 0
    rw [lie_add,bx,by',add_zero]
  smul_mem' := by
    intro c x hx i z hz
    obtain ⟨dx,bx⟩ := hx i z hz
    have hd := DbarAt.scale dx c
    rw [smul_zero] at hd
    refine ⟨hd,?_⟩
    change ⁅higgsPart P i z,c • x.val i z⁆ = 0
    rw [lie_smul,bx,smul_zero]

theorem hol_transition (J : AdjointFrames j L) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
    (g : ℂ → L) (hg : HolAt g (j.e k x)) :
    HolAt (fun z => J.g i k ((j.e i).symm z) (g (j.e k ((j.e i).symm z)))) (j.e i x) := by
  intro l
  let e := Module.finBasis ℂ L
  let t := fun z => j.e k ((j.e i).symm z)
  let G := fun z => J.g i k ((j.e i).symm z)
  have he (z : ℂ) : l (G z (g (t z))) =
      ∑ r, e.coord r (g (t z)) * l (G z (e r)) := by
    calc
      _ = l (G z (∑ r, e.coord r (g (t z)) • e r)) :=
        congrArg (fun v => l (G z v)) (e.sum_repr _).symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  change DifferentiableAt ℂ (fun z => l (G z (g (t z)))) _
  rw [funext he]
  apply DifferentiableAt.fun_sum
  intro r _
  have ht : t (j.e i x) = j.e k x := by dsimp [t]; rw [(j.e i).left_inv hi]
  have h : DifferentiableAt ℂ (fun w => e.coord r (g w)) (t (j.e i x)) :=
    by rw [ht]; exact hg _
  exact (h.comp (j.e i x) (j.compatible i k x hi hk)).mul (J.hol i k x hi hk (e r) l)

/-- A local holomorphic limit which commutes with the Higgs field and
satisfies the chart transitions extends to a global section in the
kernel of both first-order observations. -/
theorem glue_limits (P : HiggsData J) {α : Type*} (i : α → ι) (W : α → Set ℂ)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (g : α → ℂ → L) (hg : ∀ a z, z ∈ interior (W a) → HolAt (g a) z)
    (hb : ∀ a z, z ∈ interior (W a) → ⁅higgsPart P (i a) z,g a z⁆ = 0)
    (htr : ∀ a b x, x ∈ (j.e (i a)).source → x ∈ (j.e (i b)).source →
      j.e (i a) x ∈ interior (W a) → j.e (i b) x ∈ interior (W b) →
      g a (j.e (i a) x) = J.g (i a) (i b) x (g b (j.e (i b) x))) :
    ∃ s ∈ flatSections P, ∀ a z, z ∈ (j.e (i a)).target → z ∈ interior (W a) →
      s.val (i a) z = g a z := by
  classical
  choose r hr hr' using hc
  let T := fun (k : ι) x => J.g k (i (r x)) x (g (r x) (j.e (i (r x)) x))
  let f := fun k z => if z ∈ (j.e k).target then T k ((j.e k).symm z) else 0
  have hf (k : ι) (x : X) (hx : x ∈ (j.e k).source) :
      f k (j.e k x) = T k x := by simp [f,(j.e k).map_source hx,(j.e k).left_inv hx]
  have ha (k : ι) (a : α) (x : X) (hx : x ∈ (j.e k).source)
      (hx' : x ∈ (j.e (i a)).source) (hw : j.e (i a) x ∈ interior (W a)) :
      f k (j.e k x) = J.g k (i a) x (g a (j.e (i a) x)) := by
    rw [hf k x hx]
    unfold T
    rw [htr (r x) a x (hr x) hx' (hr' x) hw,J.cocycle _ _ _ _ hx (hr x) hx']
  have hol (k : ι) (z : ℂ) (hz : z ∈ (j.e k).target) : HolAt (f k) z := by
    let x := (j.e k).symm z
    have hx : j.e k x = z := (j.e k).right_inv hz
    have hh := hol_transition J k (i (r x)) x ((j.e k).map_target hz)
      (hr x) (g (r x)) (hg _ _ (hr' x))
    rw [hx] at hh
    intro l
    apply (hh l).congr_of_eventuallyEq
    have h₁ := (j.e k).symm.continuousAt hz
    have h₂ := ((j.e (i (r x))).continuousAt (hr x)).comp h₁
    filter_upwards [(j.e k).open_target.eventually_mem hz,
      h₁.eventually ((j.e (i (r x))).open_source.eventually_mem (hr x)),
      h₂.eventually (isOpen_interior.eventually_mem (hr' x))] with w hw hk' hw'
    have h := ha k (r x) ((j.e k).symm w) ((j.e k).map_target hw) hk' hw'
    rw [(j.e k).right_inv hw] at h
    exact congrArg l h
  have hs : f ∈ forms J (fun _ => 1) := by
    refine ⟨fun k z hz => by simp [f,hz],?_,?_⟩
    · intro k z hz l
      have hd : DifferentiableOn ℂ (fun w => l (f k w)) (j.e k).target :=
        fun w hw => (hol k w hw l).differentiableWithinAt
      exact ((hd.analyticAt ((j.e k).open_target.mem_nhds hz)).contDiffAt).restrict_scalars ℝ
    · intro k m x hx hy
      rw [hf k x hx,hf m x hy,one_smul]
      exact (J.cocycle k m _ x hx hy (hr x) _).symm
  refine ⟨⟨f,hs⟩,?_,?_⟩
  · intro k z hz
    constructor
    · intro l
      rw [map_zero]
      exact ScalarBar.ofHol (hol k z hz l)
    · let x := (j.e k).symm z
      have hx : j.e k x = z := (j.e k).right_inv hz
      have hk : x ∈ (j.e k).source := (j.e k).map_target hz
      change ⁅higgsPart P k z,f k z⁆ = 0
      rw [← hx,hf k x hk,(q_form P).2.2 k (i (r x)) x hk (hr x)]
      unfold T
      rw [smul_lie,← J.bracket _ _ _ hk (hr x),hb _ _ (hr' x),map_zero,smul_zero]
  · intro a z hz hw
    have h := ha (i a) a ((j.e (i a)).symm z) ((j.e (i a)).map_target hz)
      ((j.e (i a)).map_target hz) (by rwa [(j.e (i a)).right_inv hz])
    rw [J.unitLaw _ _ ((j.e (i a)).map_target hz),(j.e (i a)).right_inv hz] at h
    exact h

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
