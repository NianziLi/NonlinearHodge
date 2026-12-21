import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactRealFormMetricDescent
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian

noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}

lemma chartDifferential_eq_mfderiv {f : M → M}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (p : M) (v : E) :
    chartDifferential E E f p v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p v := by
  have hd := ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hr : Set.range 𝓘(ℝ,E) = univ := Set.eq_univ_of_forall fun t => ⟨t,rfl⟩
  rw [hr,hasFDerivWithinAt_univ] at hd
  exact congrArg (fun d : E →L[ℝ] E => d v) hd.fderiv

/-- Pointwise metric invariance implies equality of actual path lengths. -/
lemma invariant_pathELength {f : M → M}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (hinv : ∀ q : M, ∀ v w : E, g (f q) (chartDifferential E E f q v)
        (chartDifferential E E f q w) = g q v w)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 c) :
    letI := metricENorm g
    pathELength 𝓘(ℝ,E) (f ∘ c) 0 1 = pathELength 𝓘(ℝ,E) c 0 1 := by
  let := metricENorm g
  apply lintegral_congr
  intro t
  have hd := mfderiv_comp t ((hf _).mdifferentiableAt (by simp))
    ((hc t).mdifferentiableAt one_ne_zero)
  let v : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1
  have hv : (show E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (f ∘ c) t 1) =
      chartDifferential E E f (c t) v := by
    rw [chartDifferential_eq_mfderiv hf, hd]; rfl
  change ENNReal.ofReal (Real.sqrt (g (f (c t)) _ _)) =
    ENNReal.ofReal (Real.sqrt (g (c t) v v))
  exact congrArg (fun z : ℝ => ENNReal.ofReal (Real.sqrt z))
    ((congrArg (fun x : E => g (f (c t)) x x) hv).trans (hinv (c t) v v))

lemma riemannianEDist_nonexpanding {f : M → M}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (hinv : ∀ q : M, ∀ v w : E, g (f q) (chartDifferential E E f q v)
        (chartDifferential E E f q w) = g q v w)
    (p q : M) :
    letI := metricENorm g
    riemannianEDist 𝓘(ℝ,E) (f p) (f q) ≤ riemannianEDist 𝓘(ℝ,E) p q := by
  let := metricENorm g
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) x) := metricSMul g
  by_contra! hn
  obtain ⟨c,h0,h1,hc,hl,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hn (show (0:ℝ) < 1 by norm_num)
  have hfc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (f ∘ c) := (hf.of_le (by simp)).comp hc
  have hle := riemannianEDist_le_pathELength hfc.contMDiffOn
    (show (f ∘ c) 0 = f p from congrArg f h0) (show (f ∘ c) 1 = f q from congrArg f h1)
    zero_le_one
  rw [invariant_pathELength hf hinv hc] at hle
  exact hl.not_ge hle

/-- The left action of a group preserving the tangent metric preserves the
distance used by the Hadamard barycenter construction. -/
theorem distance_smul_eq {G : Type*} [Group G] [MulAction G M]
    (hs : ∀ a : G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z : M => a • z))
    (hinv : ∀ (a : G) (q : M) (v w : E),
      g (a • q) (chartDifferential E E (fun z : M => a • z) q v)
        (chartDifferential E E (fun z : M => a • z) q w) = g q v w)
    (a : G) (p q : M) : distance g (a • p) (a • q) = distance g p q := by
  let := metricENorm g
  have hl := riemannianEDist_nonexpanding (hs a) (hinv a) p q
  have hr := riemannianEDist_nonexpanding (hs a⁻¹) (hinv a⁻¹) (a • p) (a • q)
  simp only [inv_smul_smul] at hr
  exact congrArg ENNReal.toReal (le_antisymm hl hr)

end ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
end
