import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ReductionHorizontalSpaces
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]

open private rangeFromParity parityAndPositive differentialFormula leftExp expMinus
  from NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank
open private expContinuous expNat from NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank

/-- Properness criterion on the imaginary axes. -/
def imaginaryBound (c : ExpChart G E) (L : Subgroup G) : Prop :=
  ∀ B : Set G, IsCompact B → ∃ M : ℝ, ∀ X ∈ c.realLie L,
    c.exp (Complex.I • X) ∈ B → ‖X‖ ≤ M

/-- The rank argument uses compactness and spanning alone. -/
lemma cartanRank (c : ExpChart G E) (L : Subgroup G) (hL : IsCompact (L : Set G))
    (span : compactLie c L hL ⊔ imaginary (compactLie c L hL) = ⊤)
    (X : compactLie c L hL) (a : L) :
    LinearMap.range (differential c L hL X a) = ⊤ := by
  obtain ⟨_,hf⟩ := differentialFormula c L hL X a
  obtain ⟨hp,hs⟩ := parityAndPositive c L hL (X : E) X.property
  exact (rangeFromParity (compactLie c L hL)
    (leftExp c (Complex.I • (X : E))) (leftExp c (-(Complex.I • (X : E))))
    hp hs (differential c L hL X a) hf).trans span

open scoped Pointwise

lemma cartanProper [LocallyCompactSpace G] (c : ExpChart G E) (L : Subgroup G)
    (hL : IsCompact (L : Set G)) (hB : imaginaryBound c L) :
    IsProperMap (cartan c L hL) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let D := compactLie c L hL
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hcart : Continuous (cartan c L hL) :=
    ((expContinuous c).comp (continuous_const.smul
      (D.subtypeL.continuous.comp continuous_fst))).mul (continuous_subtype_val.comp continuous_snd)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcart,?_⟩
  intro B hc
  obtain ⟨M,hM⟩ := hB (B * (L : Set G)) (hc.mul hL)
  apply ((isCompact_closedBall (0 : D) M).prod (isCompact_univ (X := ↥L))).of_isClosed_subset
    (hc.isClosed.preimage hcart)
  rintro ⟨X,a⟩ hx
  refine ⟨?_,Set.mem_univ _⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply hM _ X.property
  exact ⟨cartan c L hL (X,a),hx,(a : G)⁻¹,L.inv_mem a.property,mul_inv_cancel_right _ _⟩

lemma imaginaryZero (c : ExpChart G E) (L : Subgroup G) (hB : imaginaryBound c L)
    (H : Subgroup G) (hH : IsCompact (H : Set G)) (X : E) (hx : X ∈ c.realLie L)
    (he : c.exp (Complex.I • X) ∈ H) : X = 0 := by
  obtain ⟨M,hM⟩ := hB H hH
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨m,hm⟩ := exists_nat_gt (M / ‖X‖)
  have hreal : (m : ℝ) • X ∈ c.realLie L := by
    intro t
    rw [smul_smul]
    exact hx _
  have hmem : c.exp (Complex.I • ((m : ℝ) • X)) ∈ H := by
    rw [smul_comm, expNat]
    exact H.pow_mem he m
  have h := hM _ hreal hmem
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ hp).mp hm)

variable [ChartedSpace E G]

/-- Openness of imaginary times compact follows from the submersion theorem
in translated exponential charts. No injectivity of the product is required. -/
lemma cartanOpen (c : ExpChart G E) (L : Subgroup G) (hL : IsCompact (L : Set G))
    (hm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) (fun z : G × G => z.1 * z.2))
    (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y)
    (span : compactLie c L hL ⊔ imaginary (compactLie c L hL) = ⊤) :
    IsOpen (range (cartan c L hL)) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨X,a⟩,rfl⟩
  let D := compactLie c L hL
  let : CompleteSpace (D × D) := FiniteDimensional.completeSpace ℝ (D × D)
  let pt := cartan c L hL (X,a)
  let q := c.exp (Complex.I • (X : E))
  let T := fun g : G => q⁻¹ * (g * (a : G)⁻¹)
  let m := fun p : D × D => cartan c L hL (X+p.1,expIn c L hL p.2 * a)
  let f := transported c L hL X a
  have defn (p : D × D) : f p = c.exp.symm (T (m p)) := by
    unfold f transported
    rw [expMinus]
  have hp : T pt = 1 := by
    change q⁻¹ * (q * (a : G) * (a : G)⁻¹) = 1
    rw [mul_inv_cancel_right,inv_mul_cancel]
  have ht : (1 : G) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have hz : c.exp.symm (1 : G) = 0 := by
    simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem
  have hm₀ : m 0 = pt := by
    change c.exp (Complex.I • ((X+(0 : D) : D) : E)) *
      (c.exp (0 : E) * (a : G)) = q * (a : G)
    rw [add_zero,c.exp_zero,one_mul]
  let R := fun z : E × E => q⁻¹ * (c.exp (Complex.I • ((X : E)+z.1)) * c.exp z.2)
  let j : D × D →L[ℝ] E × E := D.subtypeL.prodMap D.subtypeL
  have hj (p : D × D) : R (j p) = T (m p) := by
    change q⁻¹ * (c.exp (Complex.I • ((X : E)+(p.1 : E))) * c.exp (p.2 : E)) =
      q⁻¹ * (c.exp (Complex.I • ((X : E)+(p.1 : E))) *
        (c.exp (p.2 : E) * (a : G)) * (a : G)⁻¹)
    rw [←mul_assoc (c.exp _) (c.exp _) (a : G),mul_inv_cancel_right]
  have dR : MDifferentiable 𝓘(ℂ,E × E) 𝓘(ℂ,E) R := by
    intro z
    have dp : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun u : E × E => Complex.I • ((X : E) + u.1)) z :=
      mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
    have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun u : E × E => u.2) z :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    have mul {a b : E × E → G}
        (da : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) a z)
        (db : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b z) :
        MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun w => a w * b w) z :=
      (hm _).comp z (da.prodMk db)
    exact mul mdifferentiableAt_const (mul ((hol _).comp z dp) ((hol _).comp z ds))
  have R₀ : R 0 = 1 := by rw [←j.map_zero,hj,hm₀,hp]
  have hR : Tendsto R (𝓝 0) (𝓝 1) := R₀ ▸ dR.continuous.tendsto 0
  have ds : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (c.exp.symm ∘ R) z := by
    filter_upwards [hR.eventually di] with z hz'
    exact mdifferentiableAt_iff_differentiableAt.mp (hz'.comp z (dR z))
  have df : ContDiffAt ℝ ∞ f 0 := by
    have fe : f = (c.exp.symm ∘ R) ∘ j := by
      funext p
      simp only [Function.comp_apply,hj,defn]
    rw [fe]
    have h := contDiffAt_of_eventually_differentiableAt ds
    rw [←j.map_zero] at h
    exact h.comp 0 j.contDiff.contDiffAt
  have d := df.hasStrictFDerivAt (df.differentiableAt (by simp)).hasFDerivAt (by simp)
  have op := d.map_nhds_eq_of_surj (cartanRank c L hL span X a)
  have fz : f 0 = 0 := by rw [defn,hm₀,hp,hz]
  rw [fz] at op
  have n : Tendsto (fun y => T (m y)) (𝓝 0) (𝓝 1) := by
    simp_rw [←hj]
    exact hR.comp (by simpa only [j.map_zero] using j.continuous.tendsto 0)
  have im : f '' {y | T (m y) ∈ c.exp.target} ∈ 𝓝 (0 : E) := by
    rw [←op]
    exact image_mem_map (n (c.exp.open_target.mem_nhds ht))
  have near : Tendsto T (𝓝 pt) (𝓝 1) := by
    rw [←hp]
    exact (show Continuous T by unfold T; fun_prop).tendsto _
  have hnear : Tendsto (c.exp.symm ∘ T) (𝓝 pt) (𝓝 0) := by
    rw [←hz]
    exact (c.exp.symm.continuousAt ht).tendsto.comp near
  filter_upwards [hnear im,near (c.exp.open_target.mem_nhds ht)] with z hz1 hz2
  obtain ⟨p,hp1,hp2⟩ := hz1
  have e : T (m p) = T z := c.exp.symm.injOn hp1 hz2 ((defn p).symm.trans hp2)
  exact ⟨(X+p.1,expIn c L hL p.2 * a),mul_right_cancel (mul_left_cancel e)⟩

variable [LocallyCompactSpace G]

theorem compactCartanMaximum (c : ExpChart G E) (L : Subgroup G)
    (hL : IsCompact (L : Set G))
    (hm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) (fun z : G × G => z.1 * z.2))
    (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y)
    (span : compactLie c L hL ⊔ imaginary (compactLie c L hL) = ⊤)
    (hB : imaginaryBound c L) :
    (∀ a : L, connectedComponent (a : G) ⊆ range (cartan c L hL)) ∧
    ∀ H : Subgroup G, IsCompact (H : Set G) → L ≤ H →
      ∀ a : L, (H : Set G) ∩ connectedComponent (a : G) ⊆ L := by
  have hopen := cartanOpen c L hL hm hol di span
  have hclosed := (cartanProper c L hL hB).isClosedMap.isClosed_range
  have hpart (a : L) : connectedComponent (a : G) ⊆ range (cartan c L hL) := by
    apply (show IsClopen (range (cartan c L hL)) from ⟨hclosed,hopen⟩).connectedComponent_subset
    refine ⟨(0,a),?_⟩
    change c.exp (Complex.I • (0 : E)) * (a : G) = (a : G)
    rw [smul_zero,c.exp_zero,one_mul]
  refine ⟨hpart,?_⟩
  rintro H hH hle a g ⟨hg,ha⟩
  obtain ⟨⟨X,k⟩,rfl⟩ := hpart a ha
  have hi : c.exp (Complex.I • (X : E)) ∈ H := by
    have hk := H.mul_mem hg (H.inv_mem (hle k.property))
    change c.exp (Complex.I • (X : E)) * (k : G) * (k : G)⁻¹ ∈ H at hk
    rwa [mul_inv_cancel_right] at hk
  have hX := imaginaryZero c L hB H hH (X : E) X.property hi
  change c.exp (Complex.I • (X : E)) * (k : G) ∈ L
  rw [hX,smul_zero,c.exp_zero,one_mul]
  exact k.property

/-- It suffices that the compact subgroup meet all components of G. -/
theorem compactCartanMaximal (c : ExpChart G E) (L : Subgroup G)
    (hL : IsCompact (L : Set G))
    (hm : MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E) (fun z : G × G => z.1 * z.2))
    (hol : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y)
    (span : compactLie c L hL ⊔ imaginary (compactLie c L hL) = ⊤)
    (hB : imaginaryBound c L)
    (hall : ∀ g : G, ∃ a : L, g ∈ connectedComponent (a : G)) :
    IsMaximalCompact L := by
  refine ⟨hL,?_⟩
  intro H hH hle g hg
  obtain ⟨a,ha⟩ := hall g
  exact (compactCartanMaximum c L hL hm hol di span hB).2 H hH hle a ⟨hg,ha⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
