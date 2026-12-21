import NonlinearBKNMorphism.Geometry.Energy.HiggsTangentQuadraticDifferential
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv 2602.13838v3, Joint moduli spaces of stable Higgs
bundles, the fixed-curve calculation used near line 2749.

We work in holomorphic frames of the reference principal bundle. The
adjoint transitions and the multiplication of first-order group points
are obtained by differentiating the group operations in an identity chart.
-/

noncomputable section

open Complex LieAlgebra Filter
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

abbrev Table (ι L : Type*) := ι → ℂ → L
abbrev Axis (n : ℕ) := Fin n → ℂ

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι}

theorem chart_comp {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (f : U → V) (x : U) {g : V → W}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x)) :
    DifferentiableAt ℂ (g ∘ f) x := hg.comp x hf

def innerIn (c : OpenPartialHomeomorph G (Axis n)) (g : G) (v : Axis n) :=
  c (g * c.symm v * g⁻¹)

def adjIn (c : OpenPartialHomeomorph G (Axis n))
    (B : Module.Basis (Fin n) ℂ L) (g : G) : L →ₗ[ℂ] L :=
  B.equivFun.symm.toLinearMap.comp
    ((fderiv ℂ (innerIn c g) 0).toLinearMap.comp B.equivFun.toLinearMap)

def orbitIn (c : OpenPartialHomeomorph G (Axis n))
    (B : Module.Basis (Fin n) ℂ L) (v : L) (l : L →ₗ[ℂ] ℂ) : Axis n → ℂ :=
  fun w => l (adjIn c B (c.symm w) v)

/-- A complex Lie group in left-translated identity charts. The basis
identifies L with the whole tangent space at the identity. The last
field is the defining differential identity for its Lie bracket. -/
structure GroupFrame (G L : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [LieRing L] [LieAlgebra ℂ L] (n : ℕ) where
  c : OpenPartialHomeomorph G (Axis n)
  one_mem : (1 : G) ∈ c.source
  center : c 1 = 0
  changeChart : ∀ (g : G) (w : Axis n), w ∈ c.target → g * c.symm w ∈ c.source →
    DifferentiableAt ℂ (fun z => c (g * c.symm z)) w
  mult : ∀ a b : G, DifferentiableAt ℂ
    (fun w : Axis n × Axis n =>
      c ((a * b)⁻¹ * ((a * c.symm w.1) * (b * c.symm w.2)))) (0, 0)
  inv : ∀ a : G, DifferentiableAt ℂ
    (fun w => c (a * (a * c.symm w)⁻¹)) 0
  B : Module.Basis (Fin n) ℂ L
  lie : ∀ (v : L) (l : L →ₗ[ℂ] ℂ), ∃ D : Axis n →L[ℂ] ℂ,
    HasFDerivAt (orbitIn c B v l) D 0 ∧ ∀ u : L, D (B.equivFun u) = l ⁅u, v⁆

theorem separate {x y : L} (h : ∀ l : L →ₗ[ℂ] ℂ, l x = l y) : x = y := by
  let B := Module.Free.chooseBasis ℂ L
  apply B.repr.injective
  apply Finsupp.ext
  intro k
  exact h (B.coord k)

theorem basis_eval (B : Module.Basis (Fin n) ℂ L)
    (l : L →ₗ[ℂ] ℂ) (x : L) :
    l x = ∑ k, B.coord k x * l (B k) := by
  calc
    l x = l (∑ k, B.coord k x • B k) := congrArg l (B.sum_repr x).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

namespace GroupFrame

variable (C : GroupFrame G L n)

def Ad (g : G) : L →ₗ[ℂ] L := adjIn C.c C.B g

theorem ad_coord (g : G) (x : L) :
    C.B.equivFun (C.Ad g x) = fderiv ℂ (innerIn C.c g) 0 (C.B.equivFun x) :=
  C.B.equivFun.apply_symm_apply _

theorem exp_zero : C.c.symm 0 = 1 := by
  have h := C.c.left_inv C.one_mem
  rw [C.center] at h
  exact h

theorem zero_mem : (0 : Axis n) ∈ C.c.target := by
  have h := C.c.map_source C.one_mem
  rw [C.center] at h
  exact h

theorem near_zero : ∀ᶠ w in 𝓝 (0 : Axis n), w ∈ C.c.target :=
  C.c.open_target.mem_nhds C.zero_mem

theorem inner_zero (g : G) : innerIn C.c g 0 = 0 := by
  simp only [innerIn, C.exp_zero, mul_one, mul_inv_cancel, C.center]

theorem inner_diff (g : G) : DifferentiableAt ℂ (innerIn C.c g) 0 := by
  have h : DifferentiableAt ℂ (fun w : Axis n => (w, (0 : Axis n))) 0 :=
    (ContinuousLinearMap.inl ℂ (Axis n) (Axis n)).differentiableAt
  have hm : DifferentiableAt ℂ (fun w : Axis n × Axis n =>
      C.c (g * (C.c.symm w.1 * (g⁻¹ * C.c.symm w.2)))) (0, 0) := by
    simpa only [one_mul, inv_inv] using C.mult 1 g⁻¹
  have hc := chart_comp (fun w : Axis n => (w, (0 : Axis n)))
    (0 : Axis n) h hm
  change DifferentiableAt ℂ (fun w : Axis n =>
    C.c (g * (C.c.symm w * (g⁻¹ * C.c.symm 0)))) 0 at hc
  change DifferentiableAt ℂ (fun w : Axis n => C.c (g * C.c.symm w * g⁻¹)) 0
  simpa only [C.exp_zero, mul_one, mul_assoc] using hc

theorem inner_near (g : G) :
    ∀ᶠ w in 𝓝 (0 : Axis n), g * C.c.symm w * g⁻¹ ∈ C.c.source := by
  have h : ContinuousAt (fun w => g * C.c.symm w * g⁻¹) 0 :=
    (continuousAt_const.mul (C.c.symm.continuousAt C.zero_mem)).mul continuousAt_const
  have hmem : g * C.c.symm 0 * g⁻¹ ∈ C.c.source := by
    simpa only [C.exp_zero, mul_one, mul_inv_cancel] using C.one_mem
  exact h.tendsto.eventually (C.c.open_source.mem_nhds hmem)

theorem Ad_one (x : L) : C.Ad 1 x = x := by
  have he : innerIn C.c (1 : G) =ᶠ[𝓝 (0 : Axis n)] id := by
    refine C.near_zero.mono ?_
    intro w hw
    change C.c (1 * C.c.symm w * (1 : G)⁻¹) = w
    rw [one_mul, inv_one, mul_one, C.c.right_inv hw]
  have hid : HasFDerivAt (id : Axis n → Axis n)
      (ContinuousLinearMap.id ℂ (Axis n)) 0 := by apply hasFDerivAt_id
  apply C.B.equivFun.injective
  rw [C.ad_coord]
  exact congrArg (fun D : Axis n →L[ℂ] Axis n => D (C.B.equivFun x))
    (hid.congr_of_eventuallyEq he).fderiv

theorem Ad_mul (g h : G) (x : L) : C.Ad (g * h) x = C.Ad g (C.Ad h x) := by
  have hd : HasFDerivAt (innerIn C.c g) (fderiv ℂ (innerIn C.c g) 0)
      (innerIn C.c h 0) := by
    rw [C.inner_zero]
    exact (C.inner_diff g).hasFDerivAt
  have he : innerIn C.c (g * h) =ᶠ[𝓝 (0 : Axis n)]
      (innerIn C.c g ∘ innerIn C.c h) := by
    refine (C.inner_near h).mono ?_
    intro w hw
    change C.c (g * h * C.c.symm w * (g * h)⁻¹) =
      C.c (g * C.c.symm (C.c (h * C.c.symm w * h⁻¹)) * g⁻¹)
    rw [C.c.left_inv hw, mul_inv_rev]
    simp only [mul_assoc]
  have hd' := (hd.comp 0 (C.inner_diff h).hasFDerivAt).congr_of_eventuallyEq he
  apply C.B.equivFun.injective
  rw [C.ad_coord, C.ad_coord, C.ad_coord]
  exact congrArg (fun D : Axis n →L[ℂ] Axis n => D (C.B.equivFun x)) hd'.fderiv

def aut (g : G) : L ≃ₗ[ℂ] L where
  toLinearMap := C.Ad g
  invFun := C.Ad g⁻¹
  left_inv := by
    intro x
    change C.Ad g⁻¹ (C.Ad g x) = x
    rw [← C.Ad_mul, inv_mul_cancel, C.Ad_one]
  right_inv := by
    intro x
    change C.Ad g (C.Ad g⁻¹ x) = x
    rw [← C.Ad_mul, mul_inv_cancel, C.Ad_one]

theorem Ad_bracket (g : G) (x y : L) :
    C.Ad g ⁅x, y⁆ = ⁅C.Ad g x, C.Ad g y⁆ := by
  apply separate
  intro l
  obtain ⟨A, hA, a⟩ := C.lie y (l.comp (C.Ad g))
  obtain ⟨D, hD, d⟩ := C.lie (C.Ad g y) l
  have hd : HasFDerivAt (orbitIn C.c C.B (C.Ad g y) l) D (innerIn C.c g 0) := by
    rw [C.inner_zero]
    exact hD
  have he : orbitIn C.c C.B y (l.comp (C.Ad g)) =ᶠ[𝓝 (0 : Axis n)]
      (orbitIn C.c C.B (C.Ad g y) l ∘ innerIn C.c g) := by
    refine (C.inner_near g).mono ?_
    intro w hw
    change l (C.Ad g (C.Ad (C.c.symm w) y)) =
      l (C.Ad (C.c.symm (C.c (g * C.c.symm w * g⁻¹))) (C.Ad g y))
    rw [C.c.left_inv hw, ← C.Ad_mul, ← C.Ad_mul,
      mul_assoc (g * C.c.symm w) g⁻¹ g, inv_mul_cancel, mul_one]
  have eq := hA.unique ((hd.comp 0 (C.inner_diff g).hasFDerivAt).congr_of_eventuallyEq he)
  calc
    l (C.Ad g ⁅x, y⁆) = A (C.B.equivFun x) := (a x).symm
    _ = D (fderiv ℂ (innerIn C.c g) 0 (C.B.equivFun x)) :=
      congrArg (fun R : Axis n →L[ℂ] ℂ => R (C.B.equivFun x)) eq
    _ = D (C.B.equivFun (C.Ad g x)) := by rw [C.ad_coord]
    _ = _ := d _

def productChart (g : G) (v : Axis n × Axis n) :=
  C.c (g⁻¹ * (C.c.symm v.1 * (g * C.c.symm v.2)))

/-- Multiplication in left-trivialized tangent coordinates. Its two
partial differentials are Ad(g⁻¹) and the identity. -/
theorem product_velocity (g : G) (x y : Axis n) :
    fderiv ℂ (C.productChart g) (0, 0) (x, y) =
      fderiv ℂ (innerIn C.c g⁻¹) 0 x + y := by
  let D := fderiv ℂ (C.productChart g) (0, 0)
  have hd : DifferentiableAt ℂ (C.productChart g) (0, 0) := by
    change DifferentiableAt ℂ (fun w : Axis n × Axis n =>
      C.c (g⁻¹ * (C.c.symm w.1 * (g * C.c.symm w.2)))) (0, 0)
    simpa only [one_mul] using C.mult 1 g
  have rule (A : Axis n →L[ℂ] Axis n × Axis n)
      (F : Axis n → Axis n) (T : Axis n →L[ℂ] Axis n)
      (hF : HasFDerivAt F T 0)
      (he : F =ᶠ[𝓝 (0 : Axis n)] (C.productChart g ∘ A)) (v : Axis n) :
      D (A v) = T v := by
    have hf : HasFDerivAt (C.productChart g) D (A 0) := by
      rw [map_zero]
      exact hd.hasFDerivAt
    have e := ((hf.comp 0 A.hasFDerivAt).congr_of_eventuallyEq he).unique hF
    exact congrArg (fun R : Axis n →L[ℂ] Axis n => R v) e
  have hl : D (x, 0) = fderiv ℂ (innerIn C.c g⁻¹) 0 x := by
    refine rule (ContinuousLinearMap.inl ℂ (Axis n) (Axis n))
      (innerIn C.c g⁻¹) (fderiv ℂ (innerIn C.c g⁻¹) 0)
      (C.inner_diff g⁻¹).hasFDerivAt ?_ x
    refine C.near_zero.mono ?_
    intro w _
    change C.c (g⁻¹ * C.c.symm w * (g⁻¹)⁻¹) =
      C.c (g⁻¹ * (C.c.symm w * (g * C.c.symm 0)))
    rw [C.exp_zero, mul_one, inv_inv, mul_assoc]
  have hr : D (0, y) = y := by
    refine rule (ContinuousLinearMap.inr ℂ (Axis n) (Axis n))
      id (ContinuousLinearMap.id ℂ (Axis n)) (by apply hasFDerivAt_id) ?_ y
    refine C.near_zero.mono ?_
    intro w hw
    change w = C.c (g⁻¹ * (C.c.symm 0 * (g * C.c.symm w)))
    rw [C.exp_zero, one_mul, ← mul_assoc, inv_mul_cancel, one_mul, C.c.right_inv hw]
  have e : ((x, 0) : Axis n × Axis n) + (0, y) = (x, y) := by
    apply Prod.ext
    · exact add_zero _
    · exact zero_add _
  change D (x, y) = fderiv ℂ (innerIn C.c g⁻¹) 0 x + y
  rw [← e, map_add, hl, hr]

theorem right_jet_velocity (g : G) (x y : L) :
    C.B.equivFun (C.Ad g⁻¹ x + y) =
      fderiv ℂ (C.productChart g) (0, 0) (C.B.equivFun x, C.B.equivFun y) := by
  rw [C.product_velocity, map_add, C.ad_coord]

end GroupFrame

variable {C : GroupFrame G L n}

/-- The reference holomorphic principal bundle. Its underlying smooth
bundle has projection π and right action act. The given frames over j
have holomorphic transition maps. -/
structure Principal (C : GroupFrame G L n) (j : CurveAtlas X ι)
    (Y : Type*) [TopologicalSpace Y] where
  π : Y → X
  act : Y → G → Y
  projection : Continuous π
  action : Continuous (fun z : Y × G => act z.1 z.2)
  unit : ∀ p, act p 1 = p
  assoc : ∀ p g h, act (act p g) h = act p (g * h)
  invariant : ∀ p g, π (act p g) = π p
  s : ι → X → Y
  tr : ι → Y → G
  sections : ∀ i, ContinuousOn (s i) (j.e i).source
  trivial : ∀ i, ContinuousOn (tr i) (π ⁻¹' (j.e i).source)
  project : ∀ i x, x ∈ (j.e i).source → π (s i x) = x
  normal : ∀ i x, x ∈ (j.e i).source → tr i (s i x) = 1
  recover : ∀ i p, π p ∈ (j.e i).source → act (s i (π p)) (tr i p) = p
  equiv : ∀ i p g, π p ∈ (j.e i).source → tr i (act p g) = tr i p * g
  hol : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    let q := fun w => (tr i (s k x))⁻¹ * tr i (s k ((j.e i).symm w))
    (∀ᶠ w in 𝓝 (j.e i x), q w ∈ C.c.source) ∧
      DifferentiableAt ℂ (fun w => C.c (q w)) (j.e i x)

namespace Principal

variable (P : Principal C j Y)

def transition (i k : ι) (x : X) := P.tr i (P.s k x)

theorem coordinate_change (i k : ι) (p : Y)
    (hi : P.π p ∈ (j.e i).source) (hk : P.π p ∈ (j.e k).source) :
    P.tr i p = P.transition i k (P.π p) * P.tr k p := by
  calc
    P.tr i p = P.tr i (P.act (P.s k (P.π p)) (P.tr k p)) :=
      congrArg (P.tr i) (P.recover k p hk).symm
    _ = _ := P.equiv i (P.s k (P.π p)) (P.tr k p)
      (by rw [P.project k _ hk]; exact hi)

/-- The adjoint bundle in the project's holomorphic frame convention. -/
def adjoint : AdjointFrames j L where
  g := fun i k x => C.aut (P.transition i k x)
  unitLaw := by
    intro i x hi v
    change C.Ad (P.tr i (P.s i x)) v = v
    rw [P.normal i x hi, C.Ad_one]
  cocycle := by
    intro i k m x hi hk hm v
    have h := P.coordinate_change i k (P.s m x)
      (by rw [P.project m x hm]; exact hi) (by rw [P.project m x hm]; exact hk)
    rw [P.project m x hm] at h
    change C.Ad (P.transition i k x) (C.Ad (P.transition k m x) v) =
      C.Ad (P.tr i (P.s m x)) v
    rw [← C.Ad_mul]
    exact congrArg (fun a => C.Ad a v) h.symm
  bracket := by
    intro i k x hi hk v w
    exact C.Ad_bracket (P.transition i k x) v w
  hol := by
    intro i k x hi hk v l
    let g := P.transition i k x
    let f := fun w => P.transition i k ((j.e i).symm w)
    let q := fun w => g⁻¹ * f w
    have q0 : q (j.e i x) = 1 := by
      dsimp only [q, f, g]
      rw [(j.e i).left_inv hi, inv_mul_cancel]
    have hmem : ∀ᶠ w in 𝓝 (j.e i x), q w ∈ C.c.source := (P.hol i k x hi hk).1
    have hq : DifferentiableAt ℂ (fun w => C.c (q w)) (j.e i x) :=
      (P.hol i k x hi hk).2
    obtain ⟨D, hD, _⟩ := C.lie v (l.comp (C.Ad g))
    have hd : HasFDerivAt (orbitIn C.c C.B v (l.comp (C.Ad g))) D
        (C.c (q (j.e i x))) := by
      rw [q0, C.center]
      exact hD
    have he : (fun w => l (C.Ad (f w) v)) =ᶠ[𝓝 (j.e i x)]
        (orbitIn C.c C.B v (l.comp (C.Ad g)) ∘ (fun w => C.c (q w))) := by
      refine hmem.mono ?_
      intro w hw
      change l (C.Ad (f w) v) = l (C.Ad g (C.Ad (C.c.symm (C.c (q w))) v))
      rw [C.c.left_inv hw, ← C.Ad_mul]
      dsimp only [q]
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hc := chart_comp (fun w : ℂ => C.c (q w)) (j.e i x) hq hd.differentiableAt
    exact (hc.hasFDerivAt.congr_of_eventuallyEq he).differentiableAt

end Principal

end ComplexFiberBundle.Geometry.Energy.HiggsJets

end
