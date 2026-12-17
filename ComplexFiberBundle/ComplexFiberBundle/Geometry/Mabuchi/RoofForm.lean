import ComplexFiberBundle.Geometry.Mabuchi.RoofDensity

noncomputable section
open Set Filter
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {A B : Bilinear n}

def roofRotation (n : ℕ) : Coord n →L[ℝ] Coord n := Complex.I • ContinuousLinearMap.id ℝ _

/-- The normalized real local form with a Hessian H. This uses exactly
the factor one half of the potential-space convention. -/
def roofForm (A H : Bilinear n) : Bilinear n :=
  let T := H.flip.comp (roofRotation n)
  A + (2:ℝ)⁻¹ • (T - T.flip)

theorem roofForm_apply (A H : Bilinear n) (a b : Coord n) :
    roofForm A H a b = A a b + (H b (Complex.I • a) - H a (Complex.I • b)) / 2 := by
  change A a b + (2 : ℝ)⁻¹ * (H b (Complex.I • a) - H a (Complex.I • b)) = _
  ring

theorem roofForm_pair (A H : Bilinear n) (a : Coord n) :
    2 * roofForm A H a (Complex.I • a) =
      2 * A a (Complex.I • a) + H a a + H (Complex.I • a) (Complex.I • a) := by
  rw [roofForm_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  ring

private theorem cont_comb {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {a b c : F → E} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous fun p => a p + (2:ℝ)⁻¹ • (b p - c p) :=
  ha.add (continuous_const.smul (hb.sub hc))

theorem roofForm_continuous :
    Continuous (fun p : Bilinear n × Bilinear n => roofForm p.1 p.2) := by
  have hf : Continuous (fun x : Bilinear n => x.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Coord n) (Coord n) ℝ).continuous
  have ht : Continuous (fun p : Bilinear n × Bilinear n => p.2.flip.comp (roofRotation n)) :=
    (hf.comp continuous_snd).clm_comp continuous_const
  exact cont_comb (E := Bilinear n) (F := Bilinear n × Bilinear n)
    continuous_fst ht (hf.comp ht)

theorem roofDensity_continuous :
    Continuous (fun p : Bilinear n × Bilinear n => volumeCoefficient (roofForm p.1 p.2)) :=
  volumeCoefficient_continuous.comp roofForm_continuous

theorem roofForm_semi {H : Bilinear n} (ha : RoofSemi A) (hs : ∀ x y, H x y = H y x)
    (hp : ∀ x, 0 ≤ 2 * A x (Complex.I • x) + H x x +
      H (Complex.I • x) (Complex.I • x)) : RoofSemi (roofForm A H) := by
  constructor
  · intro x
    rw [roofForm_apply,ha.alt,sub_self,zero_div,add_zero]
  · intro x y
    rw [roofForm_apply,roofForm_apply,ha.inv,smul_smul,smul_smul,Complex.I_mul_I,
      neg_one_smul,neg_one_smul,map_neg,map_neg,hs (Complex.I • y) x,hs (Complex.I • x) y]
    ring
  · intro x
    have h := hp x
    rw [← roofForm_pair] at h
    linarith

theorem roofForm_smooth {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] (Ω : Forms n Y) (u : Y → ℝ) (c : Patch n Y) (z a b : Coord n) :
    roofForm (Ω c z) (fderiv ℝ (fderiv ℝ (u ∘ c.param)) z) a b =
      Ω c z a b + ddc u c z a b :=
  roofForm_apply _ _ _ _

theorem roofForm_compare {H H' : Bilinear n}
    (h : ∀ x, H x x ≤ H' x x)
    (hB : ∀ a b, B a b = A a b + (H' b (Complex.I • a) - H' a (Complex.I • b)) / 2)
    (x : Coord n) :
    roofForm A H x (Complex.I • x) ≤ B x (Complex.I • x) := by
  have he : B x (Complex.I • x) = roofForm A H' x (Complex.I • x) :=
    (hB _ _).trans (roofForm_apply _ _ _ _).symm
  rw [he]
  linarith [roofForm_pair A H x,roofForm_pair A H' x,h x,h (Complex.I • x)]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
