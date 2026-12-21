import NonlinearBKNMorphism.Geometry.Mabuchi.InducedOrbitGeodesics
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeOrientation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compatibility of the two volume conventions in Proposition 5.27.
Factor a real skew matrix into pairs of rows. Its normalized alternating sum
is the determinant of the resulting frame, by antisymmetrizing in each slot.
The square is the absolute determinant of the original matrix. -/
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.VolumeComparison
open Orbit InducedOrbit KahlerVolumeOrientation
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000


private abbrev Slot (n : ℕ) := Fin n × Bool
private abbrev Table (n : ℕ) := Matrix (Slot n) (Slot n) ℝ
variable {n : ℕ}

/-- Eliminate a nonzero pair, reducing the active set of indices by two.
The argument also works for singular alternating matrices. -/
private lemma decompose {ι : Type*} [DecidableEq ι] (k : ℕ)
    (A : ι → ι → ℝ) (S : Finset ι) (hS : S.card ≤ 2*k)
    (hs : ∀ x y, A x y = -A y x) (hz : ∀ x, x ∉ S → ∀ y, A x y = 0) :
    ∃ U V : Fin k → ι → ℝ, ∀ x y, A x y =
       ∑ i, (U i x * V i y - V i x * U i y) := by
  induction k generalizing A S with
  | zero =>
    refine ⟨0,0,?_⟩
    intro x y
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa using hz x (by simp [he]) y
  | succ k ih =>
    by_cases h : ∃ a b, A a b ≠ 0
    · obtain ⟨a,b,hc⟩ := h
      have ha : a ∈ S := by
        by_contra h
        exact hc (hz a h b)
      have hb : b ∈ S := by
        by_contra h
        exact hc ((hs a b).trans (by rw [hz b h a,neg_zero]))
      have hdiag (x : ι) : A x x = 0 := by linarith only [hs x x]
      have hba : b ≠ a := by
        rintro rfl
        exact hc (hdiag _)
      let u : ι → ℝ := fun x => A x b
      let v : ι → ℝ := fun x => A a x / A a b
      let B : ι → ι → ℝ := fun x y => A x y - (u x * v y - v x * u y)
      let T := (S.erase a).erase b
      have ht : T.card ≤ 2*k := by
        dsimp only [T]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba,hb⟩),
          Finset.card_erase_of_mem ha]
        omega
      have hsk (x y : ι) : B x y = -B y x := by
        change A x y - (u x * v y - v x * u y) = -(A y x - (u y * v x - v y * u x))
        rw [hs x y]
        ring
      have hz' (x : ι) (hx : x ∉ T) (y : ι) : B x y = 0 := by
        by_cases hxa : x = a
        · subst x
          dsimp only [B,u,v]
          rw [hdiag,zero_div,zero_mul,sub_zero,mul_div_cancel₀ _ hc,sub_self]
        by_cases hxb : x = b
        · subst x
          dsimp only [B,u,v]
          rw [hdiag,zero_mul,div_self hc,one_mul,zero_sub,hs b y,sub_self]
        have hxs : x ∉ S := fun hn =>
          hx (Finset.mem_erase.mpr ⟨hxb,Finset.mem_erase.mpr ⟨hxa,hn⟩⟩)
        dsimp only [B,u,v]
        rw [hz x hxs y,hz x hxs b,hs a x,hz x hxs a]
        simp
      obtain ⟨U,V,hb'⟩ := ih B T ht hsk hz'
      refine ⟨Fin.cons u U,Fin.cons v V,?_⟩
      intro x y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,← hb']
      dsimp only [B]
      ring
    · push Not at h
      exact ⟨0,0,fun x y => by simp [h x y]⟩

private def skew (W : Table n) (i : Fin n) (x y : Slot n) :=
  W (i,false) x * W (i,true) y - W (i,true) x * W (i,false) y

private def rotate (W : Table n) : Table n :=
  Matrix.of fun (i j : Slot n) => if i.2 then -W (i.1,false) j else W (i.1,true) j

private lemma rotate_mul (P W : Table n) : rotate (P * W) = rotate P * W := by
  ext ⟨i,b⟩ j
  cases b <;> simp [rotate,Matrix.mul_apply,Finset.sum_neg_distrib]

private lemma rotate_abs_det (W : Table n) : |(rotate W).det| = |W.det| := by
  let J : Table n := rotate 1
  have hj : rotate J = -1 := by
    ext ⟨i,b⟩ j
    cases b <;> simp [J,rotate]
  have hh : J * J = -1 := by
    have hm := rotate_mul 1 J
    rw [one_mul,hj] at hm
    exact hm.symm
  have hsq : |J.det| ^ 2 = 1 := by
    rw [pow_two,← abs_mul,← Matrix.det_mul,hh,Matrix.det_neg,Matrix.det_one,
      mul_one,abs_pow,abs_neg,abs_one,one_pow]
  have hdet : |J.det| = 1 := by nlinarith [abs_nonneg J.det]
  have hm := rotate_mul 1 W
  rw [one_mul] at hm
  rw [hm,Matrix.det_mul,abs_mul]
  exact (congrArg (fun a => a * |W.det|) hdet).trans (one_mul _)

private lemma det_of_expansion (A W : Table n)
    (h : ∀ p q, A p q = ∑ i, skew W i p q) : |A.det| = W.det ^ 2 := by
  have hm : A = W.transpose * rotate W := by
    ext i j
    rw [h,Matrix.mul_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.transpose_apply,rotate,skew]
    ring
  rw [hm,Matrix.det_mul,Matrix.det_transpose,abs_mul,rotate_abs_det,← pow_two,sq_abs]

private abbrev Relabel (n : ℕ) := Equiv.Perm (Slot n)

private def signedProduct (W : Table n) (s : Finset (Fin n)) (σ : Relabel n) (i : Fin n) :=
  if i ∈ s then skew W i (σ (i,false)) (σ (i,true))
  else W (i,false) (σ (i,false)) * W (i,true) (σ (i,true))

private def term (W : Table n) (s : Finset (Fin n)) (σ : Relabel n) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, signedProduct W s σ i

private lemma step (W : Table n) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (σ : Relabel n) :
    term W (insert i s) σ =
      term W s σ + term W s (σ * Equiv.swap (i,false) (i,true)) := by
  let τ : Relabel n := Equiv.swap (i,false) (i,true)
  let R := (Finset.univ : Finset (Fin n)).erase i
  have h1 : (∏ j ∈ R, signedProduct W (insert i s) σ j) =
      ∏ j ∈ R, signedProduct W s σ j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [signedProduct,hji]
  have h2 : (∏ j ∈ R, signedProduct W s (σ * τ) j) =
      ∏ j ∈ R, signedProduct W s σ j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have ht (b : Bool) : τ (j,b) = (j,b) :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hji]) (by simp [hji])
    simp only [signedProduct,Equiv.Perm.mul_apply,ht]
  have hs : ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) =
      -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    rw [Equiv.Perm.sign_mul,show Equiv.Perm.sign τ = -1 from
      Equiv.Perm.sign_swap (by simp)]
    simp
  have factor (f : Fin n → ℝ) :
      (∏ j, f j) = (∏ j ∈ R, f j) * f i :=
    (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)).symm
  unfold term
  rw [factor (signedProduct W (insert i s) σ),factor (signedProduct W s σ),
    factor (signedProduct W s (σ * τ)),h1,h2,hs]
  generalize (∏ j ∈ R, signedProduct W s σ j) = r
  simp [signedProduct,hi,skew,τ,Equiv.Perm.mul_apply]
  ring

private lemma sum_antisym (W : Table n) (s : Finset (Fin n)) :
    (∑ σ, term W s σ) = 2 ^ s.card * W.det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul,← Matrix.det_transpose W,Matrix.det_apply']
    refine Finset.sum_congr rfl ?_
    intro σ _
    unfold term
    rw [Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    simp [signedProduct,mul_comm]
  | @insert i s hi ih =>
    let τ : Relabel n := Equiv.swap (i,false) (i,true)
    have hm : (∑ σ, term W s (σ * τ)) = ∑ σ, term W s σ :=
      Equiv.sum_comp (Equiv.mulRight τ) (term W s)
    simp_rw [step W s i hi]
    rw [Finset.sum_add_distrib,hm,ih,Finset.card_insert_of_notMem hi,pow_succ]
    ring

private def pick (W : Table n) (g : Fin n → Fin n) : Table n :=
  W.submatrix (fun p : Slot n => (g p.1,p.2)) id

private lemma sum_pick (W : Table n) :
    (∑ g : Fin n → Fin n, (pick W g).det) = (n.factorial : ℝ) * W.det := by
  let e : Equiv.Perm (Fin n) → Fin n → Fin n := fun σ => σ
  have he : Function.Injective e := fun _ _ h => Equiv.ext (congrFun h)
  have zero (g : Fin n → Fin n) (hg : g ∉ range e) : (pick W g).det = 0 := by
    have hn : ¬Function.Injective g := fun hi =>
      hg ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),rfl⟩
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    apply Matrix.det_zero_of_row_eq (i := (i,false)) (j := (j,false)) (by simp [hne])
    funext r
    simp [pick,hij]
  have same (σ : Equiv.Perm (Fin n)) : W.det = (pick W (e σ)).det := by
    let ρ : Relabel n := Equiv.prodCongrLeft (fun _ : Bool => σ)
    have hρ : Equiv.Perm.sign ρ = 1 := by
      rw [Equiv.Perm.sign_prodCongrLeft,Fintype.prod_bool,Int.units_mul_self]
    change W.det = (W.submatrix ρ id).det
    rw [Matrix.det_permute,hρ]
    simp
  rw [← Fintype.sum_of_injective e he (fun _ => W.det) (fun g => (pick W g).det) zero same]
  simp [Fintype.card_perm]

private lemma coefficient_eq_det (A : Bilinear n) (W : Table n)
    (he : ∀ x y, A (axis x) (axis y) = ∑ i, skew W i x y) :
    volumeCoefficient A = W.det := by
  classical
  have hexp (σ : Relabel n) :
      (∏ i : Fin n, A (axis (σ (i,false))) (axis (σ (i,true)))) =
      ∑ g : Fin n → Fin n, ∏ i : Fin n, signedProduct (pick W g) Finset.univ σ i := by
    simp_rw [he]
    have h := Fintype.prod_sum
      (κ := fun _ : Fin n => Fin n)
      (fun i k => skew W k (σ (i,false)) (σ (i,true)))
    simpa [signedProduct,skew,pick] using h
  have hsum (g : Fin n → Fin n) : (∑ σ, term (pick W g) Finset.univ σ) =
      2^n * (pick W g).det := by
    rw [sum_antisym,Finset.card_univ,Fintype.card_fin]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold volumeCoefficient
  simp_rw [hexp,Finset.mul_sum]
  rw [Finset.sum_comm]
  change ((∑ g : Fin n → Fin n, ∑ σ, term (pick W g) Finset.univ σ) /
    ((2:ℝ)^n * (n.factorial:ℝ))) = W.det
  simp_rw [hsum]
  rw [← Finset.mul_sum,sum_pick,div_eq_iff (mul_pos (pow_pos zero_lt_two _) hfac).ne']
  ring

/-- The normalization agrees even in complex dimension zero. -/
theorem density_eq_volumeCoefficient (A : Bilinear n)
    (ha : ∀ x, A x x = 0)
    (hJ : ∀ x y : Coord n, A (Complex.I • x) (Complex.I • y) = A x y)
    (hp : ∀ x : Coord n, x ≠ 0 → 0 < A x (Complex.I • x)) :
    Orbit.density A = volumeCoefficient A := by
  let B := fun x y : Slot n => A (axis x) (axis y)
  have hb (x y : Slot n) : B x y = -B y x := by
    have h := ha (axis x + axis y)
    rw [map_add A,add_apply,map_add (A (axis x)),
      map_add (A (axis y)),ha,ha,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨U,V,hUV⟩ := decompose n B Finset.univ
    (by simp [Slot,Fintype.card_prod,Nat.mul_comm]) hb (by simp)
  let W : Table n := Matrix.of fun p => if p.2 then V p.1 else U p.1
  have he : ∀ x y, A (axis x) (axis y) = ∑ i, skew W i x y := hUV
  have he' : ∀ x y, formMatrix A x y = ∑ i, skew W i x y := by
    intro x y
    simp only [formMatrix,Matrix.of_apply,coordinate_axis]
    exact he x y
  unfold Orbit.density
  rw [det_of_expansion _ _ he',← coefficient_eq_det A W he,
    Real.sqrt_sq (positiveVolumeCoefficient A ha hJ hp).le]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/-- The chartwise equality is only needed on the parameter domain. -/
theorem chartMass_eq_chartVolume {Ω : Forms n Y} (h : Kahler Ω) (c : Patch n Y) :
    Orbit.chartMass Ω c = chartVolume Ω c := by
  unfold Orbit.chartMass chartVolume coordinateVolume
  change Measure.map (c.param ∘ complexify)
    (((volume : Measure (RealCoord n)).restrict (complexify ⁻¹' c.dom)).withDensity
      (fun x => ENNReal.ofReal (Orbit.density (Ω c (complexify x))))) = _
  apply congrArg (Measure.map (c.param ∘ complexify))
  apply withDensity_congr_ae
  have hs : MeasurableSet (complexify ⁻¹' c.dom) :=
    c.openDom.measurableSet.preimage (realFrame n).continuous.measurable
  filter_upwards [ae_restrict_mem hs] with x hx
  obtain ⟨ha,hJ,hp,_⟩ := (h.1 c).2.2 (complexify x) hx
  exact congrArg ENNReal.ofReal (density_eq_volumeCoefficient _ ha hJ hp)

/-- The orbit metric and the Mabuchi covariant derivative use identical
measures, with the real determinant and exterior-power conventions. -/
theorem volumeOf_eq_dV {Ω : Forms n Y} (h : Kahler Ω) : Orbit.volumeOf Ω = dV Ω := by
  have he : Orbit.chartMass Ω = chartVolume Ω := funext (chartMass_eq_chartVolume h)
  rw [Orbit.volumeOf,dV,he]

end ComplexFiberBundle.Geometry.Mabuchi.VolumeComparison
end
