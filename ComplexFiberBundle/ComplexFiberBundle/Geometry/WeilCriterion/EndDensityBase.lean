import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtiyah
import ComplexFiberBundle.Cohomology.Dolbeault.LocalDolbeault

/-! The smooth auxiliary equation for Serre separation in Corollary 3.24.
A density is the coordinate coefficient of a (1,1)-form with values in
End A. A primitive carries only the holomorphic cotangent factor. -/
noncomputable section
open TopologicalSpace Topology Set Filter
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace ComplexFiberBundle.Cohomology.SerreDuality

variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "E" => V →L[ℂ] V

def Density (a : ι → ℂ → E) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (a i) (e.chart i).target) ∧
  ∀ i j s, s ∈ O i → s ∈ O j →
    a i (e.chart i s) = (J i j s 1 * star (J i j s 1)) •
      (A.T j i s).comp ((a j (e.chart j s)).comp (A.T i j s))

def ExactDensity (a : ι → ℂ → E) : Prop :=
  ∃ b : ι → ℂ → E,
    (∀ i, ContDiffOn ℝ ∞ (b i) (e.chart i).target) ∧
    (∀ i j s, s ∈ O i → s ∈ O j →
      b i (e.chart i s) = J i j s 1 •
        (A.T j i s).comp ((b j (e.chart j s)).comp (A.T i j s))) ∧
    ∀ i z, z ∈ (e.chart i).target → dbar (b i) z 1 = a i z

def TraceExact (a : ι → ℂ → E) (L : Remak.Hom A A) : Prop :=
  ∃ b : ι → ℂ → ℂ,
    (∀ i, ContDiffOn ℝ ∞ (b i) (e.chart i).target) ∧
    (∀ i j s, s ∈ O i → s ∈ O j →
      b i (e.chart i s) = J i j s 1 * b j (e.chart j s)) ∧
    ∀ i z, z ∈ (e.chart i).target → dbar (b i) z 1 =
      LinearMap.trace ℂ V ((L.matrix i ((e.chart i).symm z)).comp (a i z)).toLinearMap

end ComplexFiberBundle.Cohomology.SerreDuality
end

/-! # A smooth splitting of the endomorphism-valued cocycle

In frame i the k-th summand is minus the partition weight times the
cocycle from i to k, transported back from k to i. Its coefficient is
smooth off the support of the weight because it is locally zero there.
-/

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak

namespace ComplexFiberBundle.Cohomology.SerreDuality


variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "E" => V →L[ℂ] V

private def splitTerm (ρ : ι → S → ℂ) (z : EndCocycle e A) (i k : ι) (s : S) : E :=
  -(ρ k s • (A.T k i s).comp (z.form i k s 1))

private theorem splitTerm_change (ρ : ι → S → ℂ)
    (hs : ∀ i, tsupport (ρ i) ⊆ (O i : Set S)) (z : EndCocycle e A)
    (i j k : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (w : V) :
    (J i j s 1) • (splitTerm e A ρ z j k s (A.T i j s w)) =
      A.T i j s (splitTerm e A ρ z i k s w) + ρ k s • z.form i j s 1 w := by
  by_cases hk : s ∈ O k
  · have he : (J i j s 1) • (A.T k j s (z.form j k s 1 (A.T i j s w))) =
        A.T i j s (A.T k i s (z.form i k s 1 w)) - z.form i j s 1 w := by
      have hq : z.form j k s (J i j s 1) = (J i j s 1) • z.form j k s 1 := by
        simpa only [smul_eq_mul, mul_one] using (z.form j k s).map_smul (J i j s 1) 1
      rw [A.cocycle k i j s hk hi hj, z.closed i j k s hi hj hk, hq, map_add,
        A.cocycle j k j s hj hk hj, A.refl j s hj, smul_apply, map_smul]
      abel
    simp only [splitTerm, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_neg, map_smul, smul_neg]
    rw [smul_comm (J i j s 1) (ρ k s), he, smul_sub]
    abel
  · have h0 : ρ k s = 0 := by
      by_contra h
      exact hk (hs k (subset_closure (show s ∈ Function.support (ρ k) from h)))
    simp [splitTerm, h0]

variable [FiniteDimensional ℂ V]

private theorem splitTerm_smooth (ρ : ι → S → ℂ)
    (hρ : ∀ i k, ContDiffOn ℝ ∞ (ρ k ∘ (e.chart i).symm) (e.chart i).target)
    (hs : ∀ i, tsupport (ρ i) ⊆ (O i : Set S)) (z : EndCocycle e A) (i k : ι) :
    ContDiffOn ℝ ∞ (splitTerm e A ρ z i k ∘ (e.chart i).symm) (e.chart i).target := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  intro x hx
  let c := e.chart i
  have hcx : ContinuousAt c.symm x := c.symm.continuousAt hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hk : c.symm x ∈ O k
  · let g := fun y => (A.T k i (c.symm y)).comp (z.form i k (c.symm y) 1)
    have hg : ContDiffAt ℝ ∞ g x := by
      apply MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt
      filter_upwards [c.open_target.mem_nhds hx, hcx ((O k).isOpen.mem_nhds hk)] with y hy hyk
      have hyi : c.symm y ∈ O i := by
        change (e.chart i).symm y ∈ (O i : Set S)
        rw [← e.source]
        exact c.map_target hy
      have ht := e.in_chart hyi ((A.hol k i).mdifferentiableAt
        (((O k).isOpen.inter (O i).isOpen).mem_nhds ⟨hyk,hyi⟩))
      have hz := e.in_chart hyi ((z.hol i k).mdifferentiableAt
        (((O i).isOpen.inter (O k).isOpen).mem_nhds ⟨hyi,hyk⟩))
      rw [(e.chart i).right_inv hy] at ht hz
      exact ht.clm_comp (hz.clm_apply (differentiableAt_const (1 : ℂ)))
    exact (((hρ i k).contDiffAt (c.open_target.mem_nhds hx)).smul hg).neg
  · have ho : c.symm x ∉ tsupport (ρ k) := fun h => hk (hs k h)
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [hcx.eventually (notMem_tsupport_iff_eventuallyEq.mp ho)] with y hy
    have h0 : ρ k (c.symm y) = 0 := hy
    simp only [Function.comp_apply, splitTerm, show ρ k ((e.chart i).symm y) = 0 from h0,
      zero_smul, neg_zero]

/-- A smooth zero-cochain with the prescribed Čech difference on every
double intersection, in the given curve and bundle coordinates. -/
theorem endCocyclePartition [Fintype ι] (ρ : ι → S → ℂ)
    (hρ : ∀ i k, ContDiffOn ℝ ∞ (ρ k ∘ (e.chart i).symm) (e.chart i).target)
    (hs : ∀ i, tsupport (ρ i) ⊆ (O i : Set S)) (hsum : ∀ s, ∑ i, ρ i s = 1)
    (z : EndCocycle e A) :
    ∃ b : ι → ℂ → E, (∀ i, ContDiffOn ℝ ∞ (b i) (e.chart i).target) ∧
      ∀ i j s, s ∈ O i → s ∈ O j → ∀ w,
        (J i j s 1) • (b j (e.chart j s) (A.T i j s w)) =
          A.T i j s (b i (e.chart i s) w) + z.form i j s 1 w := by
  refine ⟨fun i x => ∑ k, splitTerm e A ρ z i k ((e.chart i).symm x), ?_, ?_⟩
  · intro i
    exact ContDiffOn.sum fun k _ => splitTerm_smooth e A ρ hρ hs z i k
  · intro i j s hi hj w
    dsimp only
    rw [(e.chart j).left_inv (e.mem hj), (e.chart i).left_inv (e.mem hi),
      sum_apply, sum_apply, Finset.smul_sum, map_sum]
    simp_rw [splitTerm_change e A ρ hs z i j _ s hi hj w]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]

end ComplexFiberBundle.Cohomology.SerreDuality
end

/-! # Scalar trace primitives from a smooth splitting

The trace of the splitting paired with a holomorphic endomorphism has
the prescribed scalar Čech difference. Subtracting a holomorphic scalar
primitive makes the trace a global one-form without changing its ∂̄.
-/

noncomputable section
open Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace ComplexFiberBundle.Cohomology.SerreDuality


variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "E" => V →L[ℂ] V
local notation "IC" => 𝓘(ℂ,ℂ)

private theorem trace_change (z : EndCocycle e A) (L : Remak.Hom A A)
    (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (a b : E)
    (he : ∀ w, (J i j s 1) • (b (A.T i j s w)) = A.T i j s (a w) + z.form i j s 1 w) :
    J i j s 1 * LinearMap.trace ℂ V ((L.matrix j s).comp b).toLinearMap =
      LinearMap.trace ℂ V ((L.matrix i s).comp a).toLinearMap + z.test L i j s 1 := by
  let T := (A.T i j s).toLinearMap
  let U := (A.T j i s).toLinearMap
  let M := (L.matrix i s).toLinearMap
  let N := (L.matrix j s).toLinearMap
  let d := (z.form i j s 1).toLinearMap
  let q := J i j s 1
  have hx : (q • b.toLinearMap) * T = T * a.toLinearMap + d := LinearMap.ext he
  have hl : N * T = T * M := LinearMap.ext (L.comm i j s hi hj)
  have ht : T * U = 1 := LinearMap.ext fun w =>
    (A.cocycle j i j s hj hi hj w).trans (A.refl j s hj w)
  have hu : U * T = 1 := LinearMap.ext fun w =>
    (A.cocycle i j i s hi hj hi w).trans (A.refl i s hi w)
  have hm : N * (d * U) = q • (N * b.toLinearMap) - T * (M * a.toLinearMap * U) := by
    rw [show d = (q • b.toLinearMap) * T - T * a.toLinearMap from
      eq_sub_iff_add_eq'.mpr hx.symm, sub_mul, mul_assoc _ T U, ht, mul_one, mul_sub,
      mul_smul_comm, ← mul_assoc N _ U, ← mul_assoc N T, hl]
    simp only [mul_assoc]
  change q * LinearMap.trace ℂ V (N * b.toLinearMap) =
    LinearMap.trace ℂ V (M * a.toLinearMap) + LinearMap.trace ℂ V (N * (d * U))
  rw [hm, map_sub, map_smul, smul_eq_mul, LinearMap.trace_mul_comm ℂ T (M * a.toLinearMap * U),
    mul_assoc _ U T, hu, mul_one]
  abel

private theorem chart_inner {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (i : ι) {f : S → W} (hf : MDifferentiableOn IC 𝓘(ℂ,W) f (O i))
    (x : ℂ) (hx : x ∈ (e.chart i).target) :
    DifferentiableAt ℂ (f ∘ (e.chart i).symm) x := by
  have hi : (e.chart i).symm x ∈ O i := by
    change (e.chart i).symm x ∈ (O i : Set S)
    rw [← e.source]
    exact (e.chart i).map_target hx
  have h := e.in_chart hi (hf.mdifferentiableAt ((O i).isOpen.mem_nhds hi))
  rwa [(e.chart i).right_inv hx] at h

/-- A scalar Čech primitive for the test of a holomorphic endomorphism
gives a smooth primitive of the corresponding trace density. -/
theorem traceExact_of_partition (z : EndCocycle e A) (b : ι → ℂ → E)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (e.chart i).target)
    (he : ∀ i j s, s ∈ O i → s ∈ O j → ∀ w,
      (J i j s 1) • (b j (e.chart j s) (A.T i j s w)) =
        A.T i j s (b i (e.chart i s) w) + z.form i j s 1 w)
    (L : Remak.Hom A A) (h : ScalarExact O J (z.test L)) :
    TraceExact e A (fun i u => dbar (b i) u 1) L := by
  obtain ⟨f,hf,hd⟩ := h
  let tr : E →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  let a := fun i x => tr.comp
    ((ContinuousLinearMap.compL ℂ V V V) (L.matrix i ((e.chart i).symm x)))
  let c := fun i x => f i ((e.chart i).symm x) 1
  have ha (i : ι) (x : ℂ) (hx : x ∈ (e.chart i).target) :
      DifferentiableAt ℂ (a i) x :=
    (differentiableAt_const tr).clm_comp
      ((ContinuousLinearMap.compL ℂ V V V).differentiableAt.comp x
        (chart_inner e i (L.hol i) x hx))
  have hc (i : ι) (x : ℂ) (hx : x ∈ (e.chart i).target) :
      DifferentiableAt ℂ (c i) x :=
    (chart_inner e i (hf i) x hx).clm_apply (differentiableAt_const (1 : ℂ))
  have hs (i : ι) (x : ℂ) (hx : x ∈ (e.chart i).target) :
      ContDiffAt ℝ ∞ (fun y => a i y (b i y)) x := by
    have hreg : ContDiffAt ℝ ∞ (a i) x :=
      MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt
        (Filter.eventually_of_mem ((e.chart i).open_target.mem_nhds hx) (ha i))
    have ev : ContDiff ℝ ∞ (fun p : ((E →L[ℂ] ℂ) × E) => p.1 p.2) :=
      (show ContDiff ℂ ∞ (fun p : ((E →L[ℂ] ℂ) × E) => p.1 p.2) from
        isBoundedBilinearMap_apply.contDiff).restrict_scalars ℝ
    exact ev.contDiffAt.comp x
      (hreg.prodMk ((hb i).contDiffAt ((e.chart i).open_target.mem_nhds hx)))
  refine ⟨fun i x => a i x (b i x) - c i x, ?_, ?_, ?_⟩
  · intro i x hx
    have hreg : ContDiffAt ℝ ∞ (c i) x :=
      MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt
        (Filter.eventually_of_mem ((e.chart i).open_target.mem_nhds hx) (hc i))
    exact ((hs i x hx).sub hreg).contDiffWithinAt
  · intro i j s hi hj
    have hq : z.test L i j s 1 = J i j s 1 * f j s 1 - f i s 1 := by
      rw [hd i j s hi hj]
      simpa only [smul_eq_mul, mul_one] using
        congrArg (fun u => u - f i s 1) ((f j s).map_smul (J i j s 1) 1)
    change tr ((L.matrix i ((e.chart i).symm (e.chart i s))).comp (b i (e.chart i s))) -
      f i ((e.chart i).symm (e.chart i s)) 1 = J i j s 1 *
        (tr ((L.matrix j ((e.chart j).symm (e.chart j s))).comp (b j (e.chart j s))) -
          f j ((e.chart j).symm (e.chart j s)) 1)
    have ht : J i j s 1 * tr ((L.matrix j s).comp (b j (e.chart j s))) =
        tr ((L.matrix i s).comp (b i (e.chart i s))) + z.test L i j s 1 :=
      trace_change e A z L i j s hi hj _ _ (he i j s hi hj)
    rw [(e.chart i).left_inv (e.mem hi), (e.chart j).left_inv (e.mem hj), mul_sub, ht, hq]
    abel
  · intro i x hx
    have hbx := ((hb i).contDiffAt ((e.chart i).open_target.mem_nhds hx)).differentiableAt
      (by simp)
    rw [dbar_sub_holomorphic ((hs i x hx).differentiableAt (by simp)) (hc i x hx),
      dbar_frame (ha i x hx) hbx]
    rfl

end ComplexFiberBundle.Cohomology.SerreDuality
end
