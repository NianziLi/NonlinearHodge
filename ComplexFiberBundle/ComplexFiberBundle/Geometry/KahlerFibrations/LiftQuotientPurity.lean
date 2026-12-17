import ComplexFiberBundle.Geometry.KahlerFibrations.MovingUnitaryFrames

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
universe u
variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

theorem baseSigmaCompact (n : ℕ) (S : Type u) [TopologicalSpace S]
    [ChartedSpace (Coord n) S] [SecondCountableTopology S] : SigmaCompactSpace S := by
  let _ : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (Coord n) S
  infer_instance

/-- (r+i s)/2 and the representative d+0i have equal classes modulo
the vertical (0,1) subspace iff their difference is of type (0,1). -/
theorem quotientClass (J : Coord m →L[ℝ] Coord m) (hJ : ∀ v, J (J v) = -v)
    (r s d : Coord m) :
    d = (2 : ℝ)⁻¹ • (r + J s) ↔ s = J (r - (2 : ℝ) • d) := by
  constructor
  · rintro rfl
    rw [smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul,
      sub_add_cancel_left,map_neg,hJ,neg_neg]
  · intro h
    rw [congrArg J h,hJ]
    have he : r + -(r - (2:ℝ) • d) = (2:ℝ) • d := by abel
    rw [he,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

theorem negImaginary (A : LiftMatrix n m) (b : Coord n) :
    -(doubledParts (positive A b)).2 = realBlock A (Complex.I • b) := by
  rw [realBlock_apply,positive_smul]
  simp only [doubledParts,smul_sub,neg_sub,Complex.star_def,Complex.conj_I,neg_smul]
  abel

/-- Purity is equality in the actual quotient, applied to the conjugate
of the positive lift at every b. Doubled parts are used to avoid fractions. -/
theorem pureClass (A : OneZeroConnection P) (i : S × Y)
    (z : TotalModel n m) (hz : z ∈ (P.chart i).target) (b : Coord n) (d : Coord m) :
    d = (2 : ℝ)⁻¹ • ((field A i b z).2 + P.J i z (field A i (Complex.I • b) z).2) ↔
      let w := doubledParts (positive (A.coeff i z) b)
      (-w.2).2 = P.J i z (w.1.2 - (2 : ℝ) • d) := by
  dsimp only
  rw [negImaginary,← realBlock_apply]
  exact quotientClass (P.J i z) (P.square_J i z hz) _ _ _

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end
