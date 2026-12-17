import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalWirtingerVariation
import ComplexFiberBundle.Geometry.ParallelTransport.AdaptedFiberDifferential
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
Li–Sheng, arXiv:2602.13838v3, §3.2, Lemma 3.15, equation dbarz_ODE.
The existing horizontalA and horizontalB are the two coefficient columns
in the horizontal ODE. Their barred partials are expressed through real
coordinate derivatives. We use them at the reference point alone to
show that the real spatial derivative of the horizontal field is complex
linear there.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.HolomorphicConnections.RealBundleTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.ParallelTransport.LiftLinearity

variable {n m : ℕ}

def axisVector {k : ℕ} (i : Fin k) : Coord k := Pi.single i (1 : ℂ)

private theorem coordinateSum {k : ℕ} (v : Coord k) :
    (∑ i : Fin k, v i • axisVector i) = v := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [axisVector]
  · intro i _ hi
    simp [axisVector,Ne.symm hi]
  · simp

private theorem pairCriterion (a b : Coord m) :
    (2 : ℂ)⁻¹ • (a + Complex.I • b) = 0 ↔ b = Complex.I • a := by
  have hn : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  rw [smul_eq_zero,or_iff_right hn]
  constructor
  · intro h
    have hi := congrArg (fun w : Coord m => Complex.I • w) h
    simp only [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,smul_zero] at hi
    have he : Complex.I • a - b = 0 := by
      rw [sub_eq_add_neg]
      exact hi
    exact (sub_eq_zero.mp he).symm
  · intro h
    rw [h,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel]

theorem barCriterion (g : Coord m → Coord m) (u v : Coord m) :
    Wirtinger.dbar g u v = 0 ↔
      fderiv ℝ g u (Complex.I • star v) = Complex.I • fderiv ℝ g u (star v) := by
  let L := fderiv ℝ g u
  have formula : Wirtinger.dbar g u v = (2 : ℂ)⁻¹ •
      (L (star v) + Complex.I • L (Complex.I • star v)) := by
    simp only [Wirtinger.dbar,Wirtinger.barD,L,realAction,
      Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [formula]
  exact pairCriterion _ _

theorem barOfComplex {g : Coord m → Coord m} {u : Coord m}
    (h : ComplexAt g u) (v : Coord m) : Wirtinger.dbar g u v = 0 :=
  (barCriterion g u v).mpr (h.2 (star v))

theorem dzOfComplex {g : Coord m → Coord m} {u : Coord m}
    (h : ComplexAt g u) (v : Coord m) :
    Wirtinger.dz g u v = fderiv ℝ g u v := by
  have formula : Wirtinger.dz g u v = (2 : ℂ)⁻¹ •
      (fderiv ℝ g u v - Complex.I • fderiv ℝ g u (Complex.I • v)) := by
    simp only [Wirtinger.dz,Wirtinger.holD,realAction,
      Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [formula,h.2 v,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,
    ← two_smul ℂ,smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]

private theorem axisLine (u v : Coord m) :
    HasDerivAt (fun r : ℝ => u + r • v) v 0 := by
  let L : ℝ →L[ℝ] Coord m := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h : HasFDerivAt (fun r : ℝ => u + r • v) L 0 :=
    L.hasFDerivAt.const_add u
  have hd : HasDerivAt (fun r : ℝ => u + r • v) (L 1) 0 := h.hasDerivAt
  have he : L 1 = v := by
    change (1 : ℝ) • v = v
    rw [one_smul]
  rwa [he] at hd

/-- The defining real partial derivatives for ∂/∂z̄ in direction v.
For a coordinate vector these are the x and y partials. -/
def HasZeroBarPartial (g : Coord m → Coord m) (u v : Coord m) : Prop :=
  ∃ a b : Coord m,
    HasDerivAt (fun r : ℝ => g (u + r • v)) a 0 ∧
    HasDerivAt (fun r : ℝ => g (u + r • (Complex.I • v))) b 0 ∧
    (2 : ℂ)⁻¹ • (a + Complex.I • b) = 0

private theorem partialCR (g : Coord m → Coord m) (u v : Coord m) :
    HasZeroBarPartial g u v ↔
      ∃ a : Coord m, HasDerivAt (fun r : ℝ => g (u + r • v)) a 0 ∧
        HasDerivAt (fun r : ℝ => g (u + r • (Complex.I • v))) (Complex.I • a) 0 := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,he⟩ := h
    rw [(pairCriterion a b).mp he] at hb
    exact ⟨a,ha,hb⟩
  · intro h
    obtain ⟨a,ha,hb⟩ := h
    exact ⟨a,Complex.I • a,ha,hb,(pairCriterion _ _).mpr rfl⟩

private theorem partialAdd {g h : Coord m → Coord m} {u v : Coord m}
    (hg : HasZeroBarPartial g u v) (hh : HasZeroBarPartial h u v) :
    HasZeroBarPartial (fun z => g z + h z) u v := by
  obtain ⟨a,ha,ha'⟩ := (partialCR g u v).mp hg
  obtain ⟨b,hb,hb'⟩ := (partialCR h u v).mp hh
  apply (partialCR _ _ _).mpr
  refine ⟨a + b,ha.add hb,?_⟩
  rw [smul_add]
  exact ha'.add hb'

private theorem partialScale (c : ℂ) {g : Coord m → Coord m} {u v : Coord m}
    (hg : HasZeroBarPartial g u v) :
    HasZeroBarPartial (fun z => c • g z) u v := by
  obtain ⟨a,ha,hb⟩ := (partialCR g u v).mp hg
  let M : Coord m →L[ℝ] Coord m := c • ContinuousLinearMap.id ℝ (Coord m)
  have scale {q : ℝ → Coord m} {d : Coord m} (hq : HasDerivAt q d 0) :
      HasDerivAt (fun r => c • q r) (c • d) 0 :=
    M.hasFDerivAt.comp_hasDerivAt 0 hq
  apply (partialCR _ _ _).mpr
  refine ⟨c • a,scale ha,?_⟩
  have he : c • (Complex.I • a) = Complex.I • (c • a) := by
    rw [smul_smul,smul_smul,mul_comm c]
  rw [← he]
  exact scale hb

private theorem partialSum {ι : Type*} (s : Finset ι)
    (g : ι → Coord m → Coord m) (u v : Coord m)
    (h : ∀ i, HasZeroBarPartial (g i) u v) :
    HasZeroBarPartial (fun z => ∑ i ∈ s, g i z) u v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hd : HasDerivAt (fun _ : ℝ => (0 : Coord m)) 0 (0 : ℝ) :=
      hasDerivAt_const _ _
    apply (partialCR _ _ _).mpr
    refine ⟨0,hd,?_⟩
    rw [smul_zero]
    exact hd
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact partialAdd (h i) ih

private theorem alongAxis {g : Coord m → Coord m} {u : Coord m}
    (hd : DifferentiableAt ℝ g u) (v : Coord m) :
    HasDerivAt (fun r : ℝ => g (u + r • v)) (fderiv ℝ g u v) 0 := by
  let q : ℝ → Coord m := fun r => u + r • v
  have hq : HasDerivAt q v 0 := axisLine u v
  have h : HasFDerivAt g (fderiv ℝ g u) (q 0) := by
    have he : q 0 = u := by
      unfold q
      rw [zero_smul,add_zero]
    rw [he]
    exact hd.hasFDerivAt
  exact h.comp_hasDerivAt 0 hq

private theorem complexFromBasis {g : Coord m → Coord m} {u : Coord m}
    (hd : DifferentiableAt ℝ g u)
    (h : ∀ j : Fin m, HasZeroBarPartial g u (axisVector j)) : ComplexAt g u := by
  let L := fderiv ℝ g u
  have hi (j : Fin m) : L (Complex.I • axisVector j) = Complex.I • L (axisVector j) := by
    obtain ⟨a,ha,hb⟩ := (partialCR g u (axisVector j)).mp (h j)
    have he : L (axisVector j) = a := (alongAxis hd (axisVector j)).unique ha
    have he' : L (Complex.I • axisVector j) = Complex.I • a :=
      (alongAxis hd (Complex.I • axisVector j)).unique hb
    exact he'.trans (congrArg (fun w : Coord m => Complex.I • w) he.symm)
  have hs (j : Fin m) (c : ℂ) : L (c • axisVector j) = c • L (axisVector j) :=
    smulOfI L (axisVector j) (hi j) c
  refine ⟨hd,?_⟩
  intro v
  change L (Complex.I • v) = Complex.I • L v
  calc
    L (Complex.I • v) = L (Complex.I • (∑ j : Fin m, v j • axisVector j)) :=
      congrArg (fun w => L (Complex.I • w)) (coordinateSum v).symm
    _ = Complex.I • L (∑ j : Fin m, v j • axisVector j) := by
      rw [Finset.smul_sum,map_sum,map_sum,Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [smul_smul,hs j (Complex.I * v j),hs j (v j),smul_smul]
    _ = Complex.I • L v := congrArg (fun w => Complex.I • L w) (coordinateSum v)

universe u
variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

/-- The two barred partials of the connection coefficients at x.
The output index α is encoded by vector equality and β by the axis j.
The first coordinate is held fixed in each partial derivative.
For the real vertical lift H in AdaptedHorizontalField, horizontalA
and horizontalB are respectively the complex-linear and conjugate-linear
columns obtained from H(eᵢ) and H(I eᵢ). Thus the second column already
represents the conjugated coefficient in the paper's equation. -/
def VanishingColumns (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (x : X) : Prop :=
  ∀ (i : Fin n) (j : Fin m),
    HasZeroBarPartial (fun z => horizontalA A K ((K.total x).1,z) i)
      (K.total x).2 (axisVector j) ∧
    HasZeroBarPartial (fun z => horizontalB A K ((K.total x).1,z) i)
      (K.total x).2 (axisVector j)

/-- The real differentiability is supplied by the horizontal variation
theorem. The barred partials of both coefficient columns are used at x
alone, with the velocity and its conjugate as fixed scalar factors. -/
theorem linearHorizontalField (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (γ : ℝ → S) (t : ℝ) (x : X) (hx : x ∈ K.total.source)
    (hf : f x = γ t) (hc : VanishingColumns A K x)
    (hd : DifferentiableAt ℝ (horizontalField A K γ t) (K.total x).2) :
    ComplexAt (horizontalField A K γ t) (K.total x).2 := by
  let v := baseChartVelocity K.base γ t
  let g (i : Fin n) (z : Coord m) :=
    v i • horizontalA A K ((K.total x).1,z) i +
      star (v i) • horizontalB A K ((K.total x).1,z) i
  have he : (K.total x).1 = K.base (γ t) :=
    (K.projection x hx).trans (congrArg K.base hf)
  apply complexFromBasis hd
  intro j
  have hs : HasZeroBarPartial (fun z => ∑ i : Fin n, g i z)
      (K.total x).2 (axisVector j) :=
    partialSum Finset.univ g (K.total x).2 (axisVector j) fun i =>
      partialAdd (partialScale (v i) (hc i j).1) (partialScale (star (v i)) (hc i j).2)
  simp only [g,v,he] at hs
  exact hs

end ComplexFiberBundle.Geometry.ParallelTransport.LiftLinearity
end
