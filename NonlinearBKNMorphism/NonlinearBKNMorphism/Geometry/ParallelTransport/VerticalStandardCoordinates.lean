import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalBeltramiScale
import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalBeltramiCorrection
import Mathlib.Tactic.Module

/-! # Standard complex coordinates at a fiber center

Every real square root of minus one on the fiber can be represented by
multiplication by i after a constant real change of variables. In those
coordinates the dilated Beltrami graph has the same smallness properties.
-/

noncomputable section
open Complex Set Filter ContinuousLinearMap
open scoped Topology ContDiff Manifold

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ}

section Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev scalarModule (K : E →L[ℝ] E) (hK : ∀ v, K (K v) = -v) :
    Module ℂ E where
  smul z v := z.re • v + z.im • K v
  one_smul v := by
    change (1:ℂ).re • v + (1:ℂ).im • K v = v
    simp
  zero_smul v := by
    change (0:ℂ).re • v + (0:ℂ).im • K v = 0
    simp
  smul_zero z := by
    change z.re • (0:E) + z.im • K 0 = 0
    simp
  smul_add z u v := by
    change z.re • (u+v) + z.im • K (u+v) = z.re • u + z.im • K u +
      (z.re • v + z.im • K v)
    simp only [map_add, smul_add]
    abel
  add_smul z w v := by
    change (z+w).re • v + (z+w).im • K v =
      z.re • v + z.im • K v + (w.re • v + w.im • K v)
    simp only [add_re,add_im,add_smul]
    abel
  mul_smul z w v := by
    change (z*w).re • v + (z*w).im • K v =
      z.re • (w.re • v + w.im • K v) + z.im • K (w.re • v + w.im • K v)
    simp only [mul_re,mul_im,map_add,map_smul,hK]
    module

private theorem toStandard [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = Module.finrank ℝ (Coord m)) (K : E →L[ℝ] E)
    (hK : ∀ v, K (K v) = -v) :
    ∃ e : E ≃L[ℝ] Coord m, ∀ v, e (K v) = I • e v := by
  let _ := scalarModule K hK
  let _ : IsScalarTower ℝ ℂ E := IsScalarTower.of_algebraMap_smul (by
    intro r v
    change (r:ℂ).re • v + (r:ℂ).im • K v = r • v
    simp)
  let _ := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have he : Module.finrank ℂ E = Module.finrank ℂ (Coord m) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank ℝ ℂ by
      rw [finrank_real_complex]; decide)
    rw [Module.finrank_mul_finrank, Module.finrank_mul_finrank, h]
  let e : E ≃ₗ[ℂ] Coord m := LinearEquiv.ofFinrankEq E (Coord m) he
  refine ⟨(e.restrictScalars ℝ).toContinuousLinearEquiv,fun v => ?_⟩
  have eq : I • v = K v := by
    change I.re • v + I.im • K v = K v
    simp
  change e (K v) = I • e v
  rw [← eq,map_smul]

end Linear

def standard (m : ℕ) : EndR m := I • ContinuousLinearMap.id ℝ (Coord m)

theorem standard_apply (v : Coord m) : standard m v = I • v := rfl

theorem standard_square (v : Coord m) : standard m (standard m v) = -v := by
  rw [standard_apply, standard_apply, smul_smul, I_mul_I, neg_one_smul]

theorem standard_equiv {K : EndR m} (hK : ∀ v, K (K v) = -v) :
    ∃ e : Coord m ≃L[ℝ] Coord m, ∀ v, e (K v) = standard m (e v) :=
  toStandard rfl K hK

variable {J : Field n m} {U : Set (TotalModel n m)} {p : TotalModel n m}

abbrev FiberEquiv (m : ℕ) := Coord m ≃L[ℝ] Coord m

def act (e : FiberEquiv m) : TotalModel n m ≃L[ℝ] TotalModel n m :=
  (ContinuousLinearEquiv.refl ℝ (Coord n)).prodCongr e

def rotate (e : FiberEquiv m) (J : Field n m) (x : TotalModel n m) : EndR m :=
  e.toContinuousLinearMap.comp ((J (act e.symm x)).comp e.symm.toContinuousLinearMap)

theorem act_apply (e : FiberEquiv m) (x : TotalModel n m) :
    act e x = (x.1,e x.2) := rfl

theorem act_back (e : FiberEquiv m) (x : TotalModel n m) :
    act e.symm (act e x) = x := by simp only [act_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem rotate_apply (e : FiberEquiv m) (J : Field n m) (x : TotalModel n m) (v : Coord m) :
    rotate e J x v = e (J (act e.symm x) (e.symm v)) := rfl

theorem rotate_center (e : FiberEquiv m) (he : ∀ v, e (J p v) = standard m (e v)) :
    rotate e J (act e p) = standard m := by
  apply ContinuousLinearMap.ext
  intro v
  rw [rotate_apply,act_back,he,ContinuousLinearEquiv.apply_symm_apply]

theorem rotate_smooth (e : FiberEquiv m) {x : TotalModel n m}
    (hJ : ContDiffAt ℝ ∞ J (act e.symm x)) :
    ContDiffAt ℝ ∞ (rotate e J) x :=
  contDiffAt_const.clm_comp ((hJ.comp x (act e.symm).contDiff.contDiffAt).clm_comp contDiffAt_const)

theorem rotate_square (e : FiberEquiv m) {x : TotalModel n m}
    (hs : ∀ v, J (act e.symm x) (J (act e.symm x) v) = -v) (v : Coord m) :
    rotate e J x (rotate e J x v) = -v := by
  rw [rotate_apply,rotate_apply,ContinuousLinearEquiv.symm_apply_apply,hs,map_neg,
    ContinuousLinearEquiv.apply_symm_apply]

theorem rotate_nijenhuis (e : FiberEquiv m) {x : TotalModel n m}
    (hJ : ContDiffAt ℝ ∞ J (act e.symm x))
    (hint : ∀ v w, verticalNijenhuis J (act e.symm x) v w = 0) (v w : Coord m) :
    verticalNijenhuis (rotate e J) x v w = 0 := by
  let φ := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Coord n) (Coord m))
  have eq (y : TotalModel n m) (z : Coord m) : verticalD φ y z = e.symm z := by
    rw [verticalD_apply,φ.hasFDerivAt.fderiv]
    rfl
  have hi : ∀ᶠ y in 𝓝 x, ∀ z, J (over φ y) (verticalD φ y z) =
      verticalD φ y (rotate e J y z) := by
    filter_upwards with y z
    rw [eq,eq,rotate_apply,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have h := verticalNijenhuis_natural (φ := φ) φ.contDiff.contDiffAt
    ((rotate_smooth e hJ).differentiableAt (by simp))
    (hJ.differentiableAt (by simp)) hi v w
  rw [show over φ x = act e.symm x from rfl, hint, eq] at h
  exact e.symm.injective (h.symm.trans (map_zero e.symm).symm)

/-- A coefficient on the unit ball with respect to the standard complex
structure in the fiber, including the actual tensor conditions and
the compatibility needed for the next change of coordinates. -/
def StandardGraph (J : Field n m) (k : ℕ) (ε : ℝ) : Prop :=
  J 0 = standard m ∧ SmallGraph (standard m) (fun x => graph (standard m) (J x)) k ε ∧
    ∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ ∞ J x ∧ (∀ v, J x (J x v) = -v) ∧
      (∀ v w, verticalNijenhuis J x v w = 0) ∧
      (frame (standard m) (J x)).IsInvertible ∧
      ∀ D, (∀ v, equation (standard m) (graph (standard m) (J x)) D v = 0) ↔
        ∀ v, D (J x v) = I • D v

private theorem standard_dilation (ho : IsOpen U) (hp : p ∈ U)
    (hJ : ContDiffOn ℝ ∞ J U) (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) (hc : J p = standard m)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + r • x ∈ U) ∧
      StandardGraph (fun x => J (p + r • x)) k ε := by
  have loc := local_graph ho hp hJ hs hn he
  dsimp only at loc
  rw [hc] at loc
  obtain ⟨h₀,V,sub,ov,pv,sm,hv⟩ := loc
  let A := fun z => graph (standard m) (J z)
  have zero : A p = 0 := by unfold A; rw [hc,h₀]
  obtain ⟨r,hr,small⟩ := dilation_small ov pv sm zero k he
  have cc (x : TotalModel n m) : ContDiffAt ℝ ∞ (fun z => p + r • z) x :=
    contDiffAt_const.add (show ContDiffAt ℝ ∞ (r • ContinuousLinearMap.id ℝ
      (TotalModel n m) : TotalModel n m →L[ℝ] TotalModel n m) x from
      (r • ContinuousLinearMap.id ℝ (TotalModel n m)).contDiff.contDiffAt)
  have sb : SmallGraph (standard m) (fun x => A (p + r • x)) k ε := by
    refine ⟨?_,?_⟩
    · simpa only [smul_zero,add_zero] using zero
    intro x hx
    obtain ⟨inV,bd⟩ := small x hx
    obtain ⟨_,_,anti,_,ok,_⟩ := hv _ inV
    have ha : ContDiffAt ℝ ∞ A (p + r • x) := ov.contDiffOn_iff.mp sm inV
    have ok' := ok.dilation (p := p) (x := x) (r := r) (ha.differentiableAt (by simp))
    exact ⟨ContDiffAt.comp x (g := A) ha (cc x),anti,bd,ok',ok'.bound⟩
  refine ⟨r,hr,fun x hx => sub (small x hx).1,?_,sb,?_⟩
  · simpa only [smul_zero,add_zero] using hc
  intro x hx
  have h := (small x hx).1
  have smooth : ContDiffAt ℝ ∞ (fun y => J (p + r • y)) x :=
    (ho.contDiffOn_iff.mp hJ (sub h)).comp x (cc x)
  have square := hs _ (sub h)
  obtain ⟨_,hi,_,_,_,e⟩ := hv _ h
  refine ⟨smooth,square,?_,hi,e⟩
  exact (compatible_iff standard_square smooth square hi).mp ((sb.2 x hx).2.2.2.1)

/-- Starting with an integrable tensor in the given product coordinates,
put the center into standard form and shrink all coefficients through
any prescribed finite order on the closed unit ball. -/
theorem verticalStandardCoordinates (ho : IsOpen U) (hp : p ∈ U)
    (hJ : ContDiffOn ℝ ∞ J U) (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (e : FiberEquiv m) (r : ℝ), 0 < r ∧ (∀ v, e (J p v) = I • e v) ∧
      (∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + r • act e.symm x ∈ U) ∧
      StandardGraph (fun x => rotate e J (act e p + r • x)) k ε := by
  obtain ⟨e,heq⟩ := standard_equiv (hs _ hp)
  let V := (act (n := n) e.symm) ⁻¹' U
  have ov : IsOpen V := ho.preimage (act e.symm).continuous
  have pv : act e p ∈ V := by
    change act e.symm (act e p) ∈ U
    rw [act_back]
    exact hp
  have smooth : ContDiffOn ℝ ∞ (rotate e J) V :=
    ov.contDiffOn_iff.mpr fun _ hq => rotate_smooth e (ho.contDiffOn_iff.mp hJ hq)
  have square := fun q (hq : q ∈ V) => rotate_square (x := q) e (hs _ hq)
  have nat := fun q (hq : q ∈ V) =>
    rotate_nijenhuis (x := q) e (ho.contDiffOn_iff.mp hJ hq) (hn _ hq)
  obtain ⟨r,hr,sub,small⟩ := standard_dilation ov pv smooth square nat (rotate_center e heq) k he
  refine ⟨e,r,hr,heq,?_,small⟩
  intro x hx
  have h : act e.symm (act e p + r • x) ∈ U := sub x hx
  rwa [map_add,act_back,map_smul] at h


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
