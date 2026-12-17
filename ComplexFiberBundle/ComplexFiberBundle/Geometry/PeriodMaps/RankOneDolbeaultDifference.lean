import ComplexFiberBundle.Geometry.PeriodMaps.PeriodLattice
import ComplexFiberBundle.Geometry.Twisting.TwistedSimpsonOperators
import ComplexFiberBundle.Geometry.PeriodMaps.GaussManinLift
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodSymplectic

/-! Li–Sheng, Proposition 6.18, §6.2. Arbitrary symmetric periods and the actual lattice quotient. -/
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NzLean.VariationNonabelianHodgeStructure.Definition62
open NzLean.VariationNonabelianHodgeStructure.GaussManin615
open ComplexFiberBundle.Geometry.Twisting
open ComplexFiberBundle.Geometry.Twisting.Simpson

namespace NzLean.VariationNonabelianHodgeStructure.RankOne618
variable {k : ℕ}

def upper (M : Fin k → Fin k → ℂ) : BaseC k := fun e => M e.1.1 e.1.2

private theorem entries (M : Fin k → Fin k → ℂ) (h : ∀ i j, M i j = M j i)
    (g : ℂ →L[ℝ] ℝ) (i j : Fin k) :
    ∑ e, g (upper M e) * entry e i j = g (M i j) := by
  wlog hij : i ≤ j generalizing i j
  · simp_rw [entry_symmetric _ i j]
    rw [this j i (le_of_not_ge hij), h]
  rw [Finset.sum_eq_single (⟨(i,j), hij⟩ : IJ k)]
  · by_cases he : i = j
    · subst j
      simp [entry, kronecker, upper]
    · simp [entry, kronecker, upper, he]
  · rintro ⟨⟨a,b⟩,hab⟩ _ hn
    have hf : ¬(a = i ∧ b = j) := by
      rintro ⟨rfl,rfl⟩
      exact hn rfl
    have hr : ¬(b = i ∧ a = j) := by
      rintro ⟨rfl,rfl⟩
      exact hf ⟨le_antisymm hab hij, le_antisymm hij hab⟩
    simp [entry, kronecker]
    split_ifs <;> simp_all
  · simp

theorem all_symmetric (M : Fin k → Fin k → ℂ) (h : ∀ i j, M i j = M j i)
    (g : ℂ →L[ℝ] ℝ) (x : VecR k) (i : Fin k) :
    matrixPart k g (upper M) x i = ∑ j, g (M i j) * x j := by
  change (∑ e, g (upper M e) • vij e) x i = _
  simp only [sum_apply, Finset.sum_apply,
    smul_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ e, g (upper M e) * (∑ j, entry e i j * x j) = _
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, entries M h]

theorem siegel_iff (M : Fin k → Fin k → ℂ) (h : ∀ i j, M i j = M j i) :
    Siegel (upper M) ↔ ∀ x : VecR k, x ≠ 0 →
      0 < ∑ i, x i * ∑ j, (M i j).im * x j := by
  simp only [Siegel, py, all_symmetric M h]
  rfl

private theorem unit_py (b : BaseC k) (hb : Siegel b) : IsUnit (py k b) := by
  have hinj : Function.Injective (py k b) := by
    intro x y hxy
    by_contra hn
    have hp := hb (x - y) (sub_ne_zero.mpr hn)
    rw [map_sub, hxy, sub_self] at hp
    simp at hp
  let f := (py k b).toLinearMap
  have hiff : Function.Injective f ↔ Function.Surjective f :=
    LinearMap.injective_iff_surjective
  have hf : Function.Bijective f := ⟨hinj, hiff.mp hinj⟩
  let e := LinearEquiv.ofBijective f hf
  refine ⟨⟨py k b, e.symm.toLinearMap.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact e.apply_symm_apply x
  · apply ContinuousLinearMap.ext
    intro x
    exact e.symm_apply_apply x

def periodY (b : BaseC k) (hb : Siegel b) : VecR k ≃ₗ[ℝ] VecR k :=
  (ContinuousLinearEquiv.ofUnit (unit_py b hb).unit).toLinearEquiv

theorem periodY_symm (b : BaseC k) (hb : Siegel b) (w : VecR k) :
    (periodY b hb).symm w = Ring.inverse (py k b) w := by
  let y := (unit_py b hb).unit
  have hy : (↑y : EndR k) = py k b := rfl
  have hi : Ring.inverse (py k b) = (↑(y⁻¹) : EndR k) := by
    rw [← hy]
    simp
  rw [hi]
  rfl

/-- Project iA(v,Bv) to the positive eigenspace. -/
def projected (Y : VecR k ≃ₗ[ℝ] VecR k) (v : PointR k) : PointR k :=
  (2 : ℝ)⁻¹ • (-structureA Y (structureB v) + structureB (structureA Y v))

theorem projected_eq (Y : VecR k ≃ₗ[ℝ] VecR k) (v : PointR k) :
    projected Y v = structureB (structureA Y v) := by
  rw [projected, structures_anticommute, neg_neg, ← two_smul ℝ,
    smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

universe u

/-- θ = (-i V p/2, 0). -/
theorem rankOne_value (p : PairR k) (e : IJ k) :
    (packC k (realHiggs (vij e) p).1, packC k (realHiggs (vij e) p).2) =
    ((-(Complex.I / 2)) • packC k (vij e p.1, vij e p.2), (0 : VecC k)) := by
  apply Prod.ext
  · funext j
    apply Complex.ext <;>
      simp [packC, component, realHiggs]
  · funext j
    apply Complex.ext <;> simp [packC, component, realHiggs]

/-- Projected conjugate on a symmetric direction. -/
def conjugateColumn (b : BaseC k) (hb : Siegel b) (p : PairR k)
    (e : IJ k) : FibreC k :=
  let w := projected (periodY b hb) (realHiggs (vij e) p)
  (packC k w.1, packC k w.2)

theorem conjugateColumn_eq (b : BaseC k) (hb : Siegel b) (p : PairR k)
    (e : IJ k) :
    conjugateColumn b hb p e = (0, pTerm b (p.1, -p.2) e) := by
  unfold conjugateColumn
  rw [projected_eq]
  apply Prod.ext
  · funext j
    apply Complex.ext <;> simp [structureA, structureB, realHiggs, packC, component]
  · funext j
    apply Complex.ext <;>
      simp [structureA, structureB, realHiggs, periodY_symm, pTerm, packC, component]

/-- Linear extension on the conjugate tangent. -/
def thetaBarPeriod (b : BaseC k) (hb : Siegel b) (p : PairR k) :
    Conj (BaseC k) →ₗ[ℂ] FibreC k :=
  (expandColumns (conjugateColumn b hb p)).comp (dbarPeriod k)

theorem thetaBarPeriod_eq (b : BaseC k) (hb : Siegel b) (p : PairR k) :
    thetaBarPeriod b hb p = dbarTensor b p := by
  have h : conjugateColumn b hb p =
      fun e => ((0 : VecC k), pTerm b (p.1, -p.2) e) :=
    funext (conjugateColumn_eq b hb p)
  rw [thetaBarPeriod, h]
  rfl

/-- Proposition 6.18 with fixed logarithmic periods. -/
theorem proposition618_log (b : BaseC k) (hb : Siegel b) (z : PointR k) :
    (vertical k).comp (thetaBarPeriod b hb (qpAt b z).2) =
      (dbarB0 b z).val - (canonicalDolbeault (baseProj k)).val := by
  rw [thetaBarPeriod_eq]
  exact ((proposition615 b hb).1 z).2.2.1.symm

/-- The covering choice is immaterial by dbarAt_eq. -/
def dbarAt (b : BaseC k) (hb : Siegel b) (a : PointR k) :
    DolbeaultOperator (baseProj k) :=
  dbarB0 b (qpAt_surjective b hb a).choose

theorem dbarAt_eq (b : BaseC k) (hb : Siegel b) (a z : PointR k)
    (hp : a.2 = (qpAt b z).2) :
    (dbarAt b hb a).val = (dbarB0 b z).val := by
  apply (proposition615 b hb).2.2.1
  rw [(qpAt_surjective b hb a).choose_spec]
  exact hp

/-- Equality of operators at every cotangent point. -/
theorem proposition618 (b : BaseC k) (hb : Siegel b) (a : PointR k) :
    (vertical k).comp (thetaBarPeriod b hb a.2) =
      (dbarAt b hb a).val - (canonicalDolbeault (baseProj k)).val := by
  obtain ⟨z, hz⟩ := qpAt_surjective b hb a
  rw [dbarAt_eq b hb a z (congrArg Prod.snd hz.symm), ← hz]
  exact proposition618_log b hb z

theorem thetaBarPeriod_smooth (b : BaseC k) (hb : Siegel b)
    (a : PointR k) (e : IJ k) :
    ContDiffAt ℝ ∞ (fun t : BaseC k × PointR k =>
      dbarTensor t.1 t.2.2 (toConj (axis e))) (b, a) ∧
    thetaBarPeriod b hb a.2 = dbarTensor b a.2 :=
  ⟨(proposition615 b hb).2.1 a e, thetaBarPeriod_eq b hb a.2⟩

def packPoint (k : ℕ) : PointR k →ₗ[ℝ] FibreC k :=
  (packC k).toLinearMap.prodMap (packC k).toLinearMap

private theorem packPoint_B (w : PointR k) :
    packPoint k (structureB w) = Complex.I • packPoint k w := by
  apply Prod.ext <;> funext j <;> apply Complex.ext <;>
    simp [packPoint, packC, component, structureB]

private theorem sum_axis (v : BaseC k) : v = ∑ e, v e • axis e := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis, Ne.symm h]
  · simp

section Comparison

variable {E F V X S Y : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace F S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
  [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
variable {q : SmoothFamily E F V X S Y}

/-- Definition 6.3 in a cotangent frame. -/
theorem thetaBarJ_chart (A B : FiberwiseComplexStructure q)
    (θ : PullbackVerticalHom B) (x : X) (u : F)
    (c : Vert q x →ₗ[ℝ] PointR k)
    (P : VecR k ≃ₗ[ℝ] VecR k)
    (hA : ∀ w, c (A.J x w) = structureA P (c w))
    (hB : ∀ w, c (B.J x w) = structureB (c w)) :
    c ((thetaBarJ A θ).coeff x u) = projected P (c (θ.toReal x u)) := by
  rw [thetaBarJ_projection]
  change c ((2 : ℝ)⁻¹ •
    (-A.J x (B.J x (θ.toReal x u)) + B.J x (A.J x (θ.toReal x u)))) = _
  rw [map_smul, map_add, map_neg, hA, hB, hB, hA]
  rfl

private theorem form_scale (B : FiberwiseComplexStructure q)
    (a : VerticalForm B true) (x : X)
    (c : Vert q x →ₗ[ℝ] PointR k)
    (hB : ∀ w, c (B.J x w) = structureB (c w))
    (z : ℂ) (v : F) :
    packPoint k (c (a.coeff x (z • v))) = star z • packPoint k (c (a.coeff x v)) := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    exact Complex.re_add_im z
  have hs : z.re • (1 : ℂ) + z.im • (-Complex.I) = star z := by
    apply Complex.ext <;> simp
  have he : z • v = z.re • v + z.im • (Complex.I • v) := by
    calc
      z • v = (z.re • (1 : ℂ) + z.im • Complex.I) • v :=
        congrArg (fun t : ℂ => t • v) hz.symm
      _ = _ := by rw [add_smul, smul_assoc, one_smul, smul_assoc]
  have hi : a.coeff x (Complex.I • v) = -(B.J x (a.coeff x v)) := a.law x v
  rw [he, map_add, map_smul, map_smul, hi,
    map_add, map_smul, map_smul, map_neg, hB,
    map_add, map_smul, map_smul, map_neg, packPoint_B,
    ← hs, add_smul, smul_assoc, smul_assoc, one_smul, neg_smul]

/-- Comparison with thetaBarJ on every vector. -/
theorem proposition618_in_frame (A B : FiberwiseComplexStructure q)
    (θ : PullbackVerticalHom B) (x : X)
    (u : BaseC k →ₗ[ℂ] F) (c : Vert q x →ₗ[ℝ] PointR k)
    (b : BaseC k) (hb : Siegel b) (z : PointR k)
    (hA : ∀ w, c (A.J x w) = structureA (periodY b hb) (c w))
    (hB : ∀ w, c (B.J x w) = structureB (c w))
    (hθ : ∀ e, c (θ.toReal x (u (axis e))) = realHiggs (vij e) (qpAt b z).2)
    (v : Conj (BaseC k)) :
    vertical k (packPoint k (c ((thetaBarJ A θ).coeff x (u (ofConj v))))) =
      ((dbarB0 b z).val - (canonicalDolbeault (baseProj k)).val) v := by
  rw [← proposition618_log b hb z, LinearMap.comp_apply]
  apply congrArg (vertical k)
  change _ = ∑ e, star (ofConj v e) • conjugateColumn b hb (qpAt b z).2 e
  conv_lhs => rw [sum_axis (ofConj v), map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul, form_scale B _ x c hB, thetaBarJ_chart A B θ x _ c _ hA hB, hθ]
  rfl
end Comparison

section
variable (b : BaseC k) (hb : Siegel b)
abbrev lat : Setoid (PointR k) := periodLattice (periodY b hb) (px k b).toLinearMap

private theorem sameP {a c : PointR k} (h : (lat b hb).r a c) : a.2 = c.2 := by
  obtain ⟨m,n,rfl⟩ := (periodUnits_eq_iff (periodY b hb) (px k b).toLinearMap a c).mp h
  exact add_zero c.2

def barOn : Quotient (lat b hb) → Conj (BaseC k) →ₗ[ℂ] FibreC k :=
  Quotient.lift (fun a : PointR k => thetaBarPeriod b hb a.2)
    (fun _ _ h => congrArg (thetaBarPeriod b hb) (sameP b hb h))

def gmOn : Quotient (lat b hb) → Conj (BaseC k) →ₗ[ℂ] QuotientModel (TangentC k) (BaseC k) :=
  Quotient.lift (fun a => (dbarAt b hb a).val) (by
    intro a c h
    obtain ⟨z,hz⟩ := qpAt_surjective b hb c
    rw [dbarAt_eq b hb a z (by rw [hz]; exact sameP b hb h),
      dbarAt_eq b hb c z (by rw [hz])])

theorem proposition618_quotient (x : Quotient (lat b hb)) :
    (vertical k).comp (barOn b hb x) =
      gmOn b hb x - (canonicalDolbeault (baseProj k)).val :=
  Quotient.inductionOn x (proposition618 b hb)

theorem noLoss : Function.Injective (vertical k) :=
  fun _ _ h => congrArg (fun z => z.1.2) h

theorem deckDerivative (m n : Fin k → ℤ) (a : PointR k) :
    fderiv ℝ (fun w => w + latticeVector (periodY b hb)
      (px k b).toLinearMap m n) a = ContinuousLinearMap.id ℝ _ :=
  ((hasFDerivAt_id a).add_const _).fderiv
end

end NzLean.VariationNonabelianHodgeStructure.RankOne618
end
