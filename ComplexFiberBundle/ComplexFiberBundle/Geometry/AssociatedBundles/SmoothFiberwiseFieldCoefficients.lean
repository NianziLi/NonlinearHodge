import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalChartDifferential
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedLiftChartChange
import ComplexFiberBundle.Geometry.AssociatedBundles.RecoverLocalPrincipalForms
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

open Filter
open scoped Manifold Topology ContDiff BigOperators
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_id td_comp)
open NzLean.HolomorphicConnections.QuotientRecovery (jac)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.FiberwiseCoefficients

/- Li–Sheng, arXiv:2602.13838v3, §2, Associated bundles, line 1068.
   This is the coefficient identification in the proof of Corollary 2.36.
   We use the principal bundle and its holomorphic trivializations from
   PrincipalGeometry. Associated fibers are realized by their coordinates
   in all principal frames. Vertical tangent coordinates transform by the
   manifold derivatives of the fiber changes. Smoothness is tested by
   real C-infinity regularity of the scalar entries in these charts. -/

universe u

section ScalarCalculus

variable {D : Type*} {F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Smooth scalar functions in complex coordinates, with real derivatives. -/
def CS (x : D) (f : D → ℂ) : Prop :=
  letI : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ ℂ D
  ContDiffAt ℝ ∞ f x

private theorem cs_const (x : D) (c : ℂ) : CS x (fun _ => c) := by
  letI : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ ℂ D
  change ContDiffAt ℝ ∞ (fun _ : D => c) x
  apply contDiffAt_const

private theorem cs_add {x : D} {f g : D → ℂ}
    (hf : CS x f) (hg : CS x g) : CS x (fun z => f z + g z) := by
  letI : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ ℂ D
  have h : ContDiffAt ℝ ∞ f x := hf
  have k : ContDiffAt ℝ ∞ g x := hg
  exact h.add k

private theorem cs_mul {x : D} {f g : D → ℂ}
    (hf : CS x f) (hg : CS x g) : CS x (fun z => f z * g z) := by
  letI : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ ℂ D
  have h : ContDiffAt ℝ ∞ f x := hf
  have k : ContDiffAt ℝ ∞ g x := hg
  exact h.mul k

private theorem cs_pair {x : D} {y : F} {f : D → ℂ} {g : F → ℂ}
    (hf : CS x f) (hg : CS y g) :
    CS (x, y) (fun z : D × F => f z.1 * g z.2) := by
  letI : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ ℂ D
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  have h : ContDiffAt ℝ ∞ f x := hf
  have k : ContDiffAt ℝ ∞ g y := hg
  have hp : ContDiffAt ℝ ∞ (Prod.fst : D × F → D) (x, y) :=
    contDiff_fst.contDiffAt
  have hq : ContDiffAt ℝ ∞ (Prod.snd : D × F → F) (x, y) :=
    contDiff_snd.contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun z : D × F => f z.1) (x, y) :=
    h.comp (x, y) hp
  have h₂ : ContDiffAt ℝ ∞ (fun z : D × F => g z.2) (x, y) :=
    k.comp (x, y) hq
  exact h₁.mul h₂

private theorem cs_slice {x : D} {y : F} {f : D × F → ℂ}
    (hf : CS (x, y) f) : CS x (fun z => f (z, y)) := by
  letI : NormedSpace ℝ D := NormedSpace.restrictScalars ℝ ℂ D
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  have h : ContDiffAt ℝ ∞ f (x, y) := hf
  have hid : ContDiffAt ℝ ∞ (id : D → D) x := contDiff_id.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun _ : D => y) x := by
    apply contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun z : D => (z, y)) x := hid.prodMk hc
  exact h.comp x hi

private theorem cs_sum {ι : Type*} {x : D} (t : Finset ι) (f : ι → D → ℂ)
    (hf : ∀ i, CS x (f i)) : CS x (fun z => ∑ i ∈ t, f i z) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact cs_const x 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact cs_add (hf i) ih

end ScalarCalculus

/-- Chart coordinates of the center. -/
def origin (M : ComplexManifold.{u}) (a : M.carrier) : M.model :=
  chartAt M.model a a

def fromChart (M : ComplexManifold.{u}) (a : M.carrier) (z : M.model) : M.carrier :=
  (chartAt M.model a).symm z

/-- A fixed vector of the chart at a expressed in the native tangent
    coordinates of the varying point. -/
def frameVector (M : ComplexManifold.{u}) (a : M.carrier) (z v : M.model) : M.model :=
  jac M (fromChart M a z) a (fromChart M a z) v

/-- Tangent vectors in the native model at each point, as in td. -/
abbrev VectorFields (M : ComplexManifold.{u}) := M.carrier → M.model

/-- A scalar component of a vector field in the chart at a. -/
def component (M : ComplexManifold.{u}) (a : M.carrier)
    (l : M.model →ₗ[ℂ] ℂ) (z : M.model) : VectorFields M →ₗ[ℂ] ℂ where
  toFun v := l (jac M a (fromChart M a z) (fromChart M a z) (v (fromChart M a z)))
  map_add' := by
    intro v w
    simp only [Pi.add_apply, map_add]
  map_smul' := by
    intro c v
    simp only [Pi.smul_apply, map_smul] <;> rfl

private theorem component_origin (M : ComplexManifold.{u}) (a : M.carrier)
    (l : M.model →ₗ[ℂ] ℂ) (v : VectorFields M) :
    component M a l (origin M a) v = l (v a) := by
  let e := chartAt M.model a
  have ha : a ∈ e.source := mem_chart_source M.model a
  have h : (e ∘ e.symm) =ᶠ[𝓝 (e a)] (id : M.model → M.model) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source ha)] with z hz
    exact e.right_inv hz
  have hd : fderiv ℂ (e ∘ e.symm) (e a) =
      fderiv ℂ (id : M.model → M.model) (e a) := by
    apply Filter.EventuallyEq.fderiv_eq
    exact h
  change l (jac M a (e.symm (e a)) (e.symm (e a)) (v (e.symm (e a)))) = l (v a)
  rw [e.left_inv ha]
  change l (fderiv ℂ (e ∘ e.symm) (e a) (v a)) = l (v a)
  rw [hd, fderiv_id] <;> rfl

/-- Biholomorphic changes of the parametrization of the model fiber. -/
structure Reparam (M : ComplexManifold.{u}) where
  e : M.carrier ≃ M.carrier
  holo : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e
  holoInv : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) e.symm

def unitParam (M : ComplexManifold.{u}) : Reparam M where
  e := Equiv.refl _
  holo := fun _ => mdifferentiableAt_id
  holoInv := fun _ => mdifferentiableAt_id

section Reparametrization

variable {M : ComplexManifold.{u}}

def paramComp (a b : Reparam M) : Reparam M where
  e := a.e.trans b.e
  holo := fun y => (b.holo (a.e y)).comp y (a.holo y)
  holoInv := fun y => (a.holoInv (b.e.symm y)).comp y (b.holoInv y)

/-- Pushforward of a vector field by the actual complex manifold differential. -/
def transport (a : Reparam M) : VectorFields M →ₗ[ℂ] VectorFields M where
  toFun v y := td 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) a.e (a.e.symm y) (v (a.e.symm y))
  map_add' := by
    intro v w
    funext y
    exact map_add (td 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) a.e (a.e.symm y))
      (v (a.e.symm y)) (w (a.e.symm y))
  map_smul' := by
    intro c v
    funext y
    exact map_smul (td 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) a.e (a.e.symm y)) c (v (a.e.symm y))

private theorem transport_unit (v : VectorFields M) : transport (unitParam M) v = v := by
  funext y
  exact td_id 𝓘(ℂ,M.model) y (v y)

private theorem transport_comp (a b : Reparam M) (v : VectorFields M) :
    transport b (transport a v) = transport (paramComp a b) v := by
  funext y
  let z := a.e.symm (b.e.symm y)
  have hz : a.e z = b.e.symm y := a.e.apply_symm_apply _
  have h := td_comp (a.holo z) (b.holo (a.e z)) (v z)
  rw [hz] at h
  exact h.symm

end Reparametrization

/-- H⁰(Y,TY) in holomorphic tangent charts. We use the atlas of the
    manifold charts and their precompositions with biholomorphisms.
    The scalar coefficients of the smooth field are complex differentiable
    throughout each chart target. -/
def HolFields (Y : ComplexManifold.{u}) : Submodule ℂ (VectorFields Y) where
  carrier := {v | ∀ (a : Reparam Y) (y : Y.carrier) (l : Y.model →ₗ[ℂ] ℂ)
    (z : Y.model), z ∈ (chartAt Y.model y).target →
    CS z (fun w => component Y y l w (transport a v)) ∧
    DifferentiableAt ℂ (fun w => component Y y l w (transport a v)) z}
  zero_mem' := by
    intro a y l z hz
    simp only [map_zero]
    exact ⟨cs_const z 0, by apply differentiableAt_const⟩
  add_mem' := by
    intro v w hv hw a y l z hz
    have h := hv a y l z hz
    have k := hw a y l z hz
    simp only [map_add]
    exact ⟨cs_add h.1 k.1, h.2.add k.2⟩
  smul_mem' := by
    intro c v hv a y l z hz
    have h := hv a y l z hz
    have hc : DifferentiableAt ℂ (fun _ : Y.model => c) z := by
      apply differentiableAt_const
    simp only [map_smul, smul_eq_mul]
    exact ⟨cs_mul (cs_const z c) h.1, hc.mul h.2⟩

section HolomorphicFields

variable {Y : ComplexManifold.{u}}

/-- The pushforward representation preserves holomorphic fields by the
    chain rule and composition of chart parametrizations. -/
def pushField (a : Reparam Y) : HolFields Y →ₗ[ℂ] HolFields Y where
  toFun v := ⟨transport a v.val, by
    intro b y l z hz
    rw [transport_comp]
    exact v.property (paramComp a b) y l z hz⟩
  map_add' := by
    intro v w
    exact Subtype.ext (map_add (transport a) v.val w.val)
  map_smul' := by
    intro c v
    exact Subtype.ext (map_smul (transport a) c v.val)

private theorem pushed_at (a : Reparam Y) (v : HolFields Y) (y : Y.carrier) :
    (pushField a v).val (a.e y) = td 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) a.e y (v.val y) := by
  change td 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) a.e (a.e.symm (a.e y))
    (v.val (a.e.symm (a.e y))) = _
  rw [a.e.symm_apply_apply]

private theorem smooth_component (v : HolFields Y) (y : Y.carrier)
    (l : Y.model →ₗ[ℂ] ℂ) :
    CS (origin Y y) (fun z => component Y y l z v.val) := by
  have hy : origin Y y ∈ (chartAt Y.model y).target :=
    (chartAt Y.model y).map_source (mem_chart_source Y.model y)
  have h := (v.property (unitParam Y) y l (origin Y y) hy).1
  rw [transport_unit] at h
  exact h

end HolomorphicFields

section FiniteEvaluation

private theorem basis_expansion {W : Type*} {ι : Type*}
    [AddCommGroup W] [Module ℂ W] [Fintype ι]
    (b : Module.Basis ι ℂ W) (l : W →ₗ[ℂ] ℂ) (v : W) :
    l v = ∑ i, b.coord i v * l (b i) := by
  classical
  have hv : (∑ i, b.coord i v • b i) = v := b.sum_repr v
  calc
    l v = l (∑ i, b.coord i v • b i) := congrArg l hv.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

private def onePlace {ι : Type*} {W : Type*} [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] (i : ι) : W →ₗ[ℂ] (ι → W) where
  toFun v j := if i = j then v else 0
  map_add' := by
    intro v w
    funext j
    by_cases h : i = j <;> simp [h]
  map_smul' := by
    intro c v
    funext j
    by_cases h : i = j <;> simp [h]

private theorem product_expansion {ι : Type*} {W : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℂ W]
    (l : (ι → W) →ₗ[ℂ] ℂ) (v : ι → W) :
    l v = ∑ i, l (onePlace i (v i)) := by
  have h : (∑ i, onePlace i (v i)) = v := by
    funext j
    rw [Finset.sum_apply]
    change (∑ i, if i = j then v i else 0) = v j
    simp
  calc
    l v = l (∑ i, onePlace i (v i)) := congrArg l h.symm
    _ = _ := by rw [map_sum]

/-- Combined evaluation at the points of a finite subset of Y. -/
def samples (Y : ComplexManifold.{u}) (t : Finset Y.carrier) :
    HolFields Y →ₗ[ℂ] (↥t → Y.model) where
  toFun v i := v.val i.val
  map_add' := by
    intro v w
    rfl
  map_smul' := by
    intro c v
    rfl

/-- Choose a finite set minimizing the dimension of the common kernel.
    Adding any point preserves that kernel, so every field in it vanishes
    at every point. -/
theorem finite_samples (Y : ComplexManifold.{u}) [FiniteDimensional ℂ (HolFields Y)] :
    ∃ t : Finset Y.carrier, Function.Injective (samples Y t) := by
  classical
  let K (t : Finset Y.carrier) : Submodule ℂ (HolFields Y) :=
    LinearMap.ker (samples Y t)
  have hn : ∃ n : ℕ, ∃ t : Finset Y.carrier, Module.finrank ℂ (K t) = n :=
    ⟨Module.finrank ℂ (K ∅), ∅, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hn
  refine ⟨t, ?_⟩
  intro v w hvw
  apply Subtype.ext
  funext y
  have hle : K (insert y t) ≤ K t := by
    intro a ha
    change samples Y (insert y t) a = 0 at ha
    change samples Y t a = 0
    funext i
    exact congrFun ha ⟨i.val, Finset.mem_insert.mpr (Or.inr i.property)⟩
  have hdim : Module.finrank ℂ (K t) ≤ Module.finrank ℂ (K (insert y t)) := by
    rw [ht]
    exact Nat.find_min' hn ⟨insert y t, rfl⟩
  have he : K (insert y t) = K t := Submodule.eq_of_le_of_finrank_le hle hdim
  have hmem : v - w ∈ K (insert y t) := by
    rw [he]
    change samples Y t (v - w) = 0
    rw [map_sub, hvw, sub_self]
  change samples Y (insert y t) (v - w) = 0 at hmem
  apply sub_eq_zero.mp
  exact congrFun hmem ⟨y, Finset.mem_insert_self y t⟩

/-- A complex-linear reconstruction operator on the full product of
    sampled tangent spaces. This also covers the zero-dimensional case. -/
theorem finite_recovery (Y : ComplexManifold.{u}) [FiniteDimensional ℂ (HolFields Y)] :
    ∃ t : Finset Y.carrier, ∃ R : (↥t → Y.model) →ₗ[ℂ] HolFields Y,
      ∀ v : HolFields Y, R (samples Y t v) = v := by
  obtain ⟨t, ht⟩ := finite_samples Y
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective (samples Y t)
    (LinearMap.ker_eq_bot.mpr ht)
  refine ⟨t, R, ?_⟩
  intro v
  exact congrArg (fun L : HolFields Y →ₗ[ℂ] HolFields Y => L v) hR

/-- Forward evaluation expands the field in a finite basis. In the
    reverse direction, restrict the jointly smooth family to finitely many
    fixed points and apply the complex-linear reconstruction operator. -/
theorem coefficients_iff {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (Y : ComplexManifold.{u}) [FiniteDimensional ℂ (HolFields Y)]
    (x : D) (F : D → HolFields Y) :
    (∀ l : HolFields Y →ₗ[ℂ] ℂ, CS x (fun z => l (F z))) ↔
    ∀ (y : Y.carrier) (l : Y.model →ₗ[ℂ] ℂ),
      CS (x, origin Y y) (fun z : D × Y.model =>
        component Y y l z.2 (F z.1).val) := by
  classical
  constructor
  · intro h y l
    let b := Module.finBasis ℂ (HolFields Y)
    let L (w : Y.model) : HolFields Y →ₗ[ℂ] ℂ :=
      (component Y y l w).comp (HolFields Y).subtype
    have he : (fun z : D × Y.model => component Y y l z.2 (F z.1).val) =
        (fun z : D × Y.model => ∑ i, b.coord i (F z.1) * L z.2 (b i)) :=
      funext fun z => basis_expansion b (L z.2) (F z.1)
    rw [he]
    refine cs_sum (x := (x, origin Y y)) Finset.univ
      (fun (i : Fin (Module.finrank ℂ (HolFields Y))) (z : D × Y.model) =>
        b.coord i (F z.1) * L z.2 (b i)) ?_
    intro i
    exact cs_pair (h (b.coord i)) (smooth_component (b i) y l)
  · intro h l
    obtain ⟨t, R, hR⟩ := finite_recovery Y
    let L : (↥t → Y.model) →ₗ[ℂ] ℂ := l.comp R
    let k (i : ↥t) : Y.model →ₗ[ℂ] ℂ := L.comp (onePlace i)
    have he : (fun z => l (F z)) =
        (fun z => ∑ i : ↥t, k i ((F z).val i.val)) := by
      funext z
      calc
        l (F z) = L (samples Y t (F z)) := congrArg l (hR (F z)).symm
        _ = _ := product_expansion L (samples Y t (F z))
    rw [he]
    refine cs_sum (x := x) Finset.univ
      (fun (i : ↥t) (z : D) => k i ((F z).val i.val)) ?_
    intro i
    have hs := cs_slice (h i.val (k i))
    change CS x (fun z => component Y i.val (k i) (origin Y i.val) (F z).val) at hs
    simpa only [component_origin] using hs

end FiniteEvaluation

/-- The input consists of a holomorphic principal G-bundle with total
    manifold T and base S, and a holomorphic left action on Y. -/
structure BundleData (T S G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] where
  principal : PrincipalGeometry T S G
  holAct : MDifferentiable (𝓘(ℂ,G.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
    (fun z : G.carrier × Y.carrier => z.1 • z.2)

namespace BundleData

variable {T S G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier] (A : BundleData T S G Y)

/-- The actual fiber of the principal bundle over t. -/
abbrev P (t : S.carrier) :=
  {p : T.carrier // A.principal.projection.toFun p = t}

variable {s : S.carrier}

theorem in_source (p : A.P s) : p.val ∈ (A.principal.chart s).source := by
  rw [(A.principal.chart s).source_eq]
  change A.principal.projection.toFun p.val ∈ (A.principal.chart s).baseSet
  rw [p.property]
  exact A.principal.covers s

/-- Principal coordinates in the trivialization centered at the base point. -/
def pcoord (p : A.P s) : G.carrier := (A.principal.chart s p.val).2

theorem pcoord_injective {p q : A.P s} (h : A.pcoord p = A.pcoord q) : p = q := by
  let e := A.principal.chart s
  have hp : p.val ∈ e.source := A.in_source p
  have hq : q.val ∈ e.source := A.in_source q
  have he : e p.val = e q.val := by
    apply Prod.ext
    · exact ((e.proj_toFun _ hp).trans p.property).trans
        ((e.proj_toFun _ hq).trans q.property).symm
    · exact h
  apply Subtype.ext
  exact (e.toOpenPartialHomeomorph.left_inv hp).symm.trans
    ((congrArg e.toOpenPartialHomeomorph.symm he).trans
      (e.toOpenPartialHomeomorph.left_inv hq))

/-- Principal right translation restricted to a fiber. -/
def shift (p : A.P s) (g : G.carrier) : A.P s :=
  ⟨(A.principal.right g).toFun p.val,
    (A.principal.right_over g p.val).trans p.property⟩

theorem pcoord_shift (p : A.P s) (g : G.carrier) :
    A.pcoord (A.shift p g) = A.pcoord p * g :=
  A.principal.right_label s p.val (A.in_source p) g

/-- The unique group element carrying p to q by right translation. -/
def ratio (p q : A.P s) : G.carrier := (A.pcoord p)⁻¹ * A.pcoord q

theorem ratio_self (p : A.P s) : A.ratio p p = 1 :=
  inv_mul_cancel (A.pcoord p)

theorem ratio_shift (p : A.P s) (g : G.carrier) : A.ratio p (A.shift p g) = g := by
  unfold ratio
  rw [A.pcoord_shift, ← mul_assoc, inv_mul_cancel, one_mul]

theorem shift_ratio (p q : A.P s) : A.shift p (A.ratio p q) = q := by
  apply A.pcoord_injective
  rw [A.pcoord_shift]
  unfold ratio
  rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem ratio_trans (p q r : A.P s) :
    A.ratio p q * A.ratio q r = A.ratio p r := by
  unfold ratio
  rw [mul_assoc, ← mul_assoc (A.pcoord q) (A.pcoord q)⁻¹ (A.pcoord r),
    mul_inv_cancel, one_mul]

/-- The holomorphic local principal frame is the inverse trivialization
    applied to the identity element of the group. -/
def frameOn (i t : S.carrier) (ht : t ∈ (A.principal.chart i).baseSet) : A.P t := by
  let e := A.principal.chart i
  let z : S.carrier × G.carrier := (t, 1)
  have hz : z ∈ e.target := by
    rw [e.target_eq]
    exact ⟨ht, Set.mem_univ _⟩
  have hp : e.toOpenPartialHomeomorph.symm z ∈ e.source :=
    e.toOpenPartialHomeomorph.map_target hz
  refine ⟨e.toOpenPartialHomeomorph.symm z, ?_⟩
  exact (e.proj_toFun _ hp).symm.trans
    (congrArg (fun a : S.carrier × G.carrier => a.1)
      (e.toOpenPartialHomeomorph.right_inv hz))

/-- A total extension used only for chartwise regularity on the open
    base set of the indicated principal trivialization. -/
def frame (i t : S.carrier) : A.P t := by
  classical
  exact if ht : t ∈ (A.principal.chart i).baseSet then A.frameOn i t ht
    else A.frameOn t t (A.principal.covers t)

theorem frame_on (i t : S.carrier) (ht : t ∈ (A.principal.chart i).baseSet) :
    A.frame i t = A.frameOn i t ht := by
  classical
  unfold frame
  rw [dif_pos ht]

/-- Each group element induces a biholomorphism of the model fiber. -/
def actChart (g : G.carrier) : Reparam Y := by
  have ha (a : G.carrier) : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun y : Y.carrier => a • y) := by
    intro y
    have hc : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,G.model)
        (fun _ : Y.carrier => a) y := mdifferentiableAt_const
    have hi : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
        (id : Y.carrier → Y.carrier) y := mdifferentiableAt_id
    exact (A.holAct (a, y)).comp y (hc.prodMk hi)
  exact {
    e := {
      toFun := fun y => g • y
      invFun := fun y => g⁻¹ • y
      left_inv := fun y => inv_smul_smul g y
      right_inv := fun y => smul_inv_smul g y }
    holo := ha g
    holoInv := ha g⁻¹ }

def actionD (g : G.carrier) (y : Y.carrier) : Y.model →L[ℂ] Y.model :=
  td 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (A.actChart g).e y

theorem actionD_one (y : Y.carrier) (w : Y.model) : A.actionD 1 y w = w := by
  have he : ((A.actChart 1).e : Y.carrier → Y.carrier) = id :=
    funext fun z => one_smul G.carrier z
  unfold actionD
  rw [he]
  exact td_id 𝓘(ℂ,Y.model) y w

theorem actionD_mul (g h : G.carrier) (y : Y.carrier) (w : Y.model) :
    A.actionD (g * h) y w = A.actionD g (h • y) (A.actionD h y w) := by
  have he : ((A.actChart (g * h)).e : Y.carrier → Y.carrier) =
      (A.actChart g).e ∘ (A.actChart h).e := funext fun z => mul_smul g h z
  unfold actionD
  rw [he]
  exact td_comp ((A.actChart h).holo y)
    ((A.actChart g).holo ((A.actChart h).e y)) w

theorem push_at (g : G.carrier) (v : HolFields Y) (y : Y.carrier) :
    (pushField (A.actChart g) v).val (g • y) = A.actionD g y (v.val y) :=
  pushed_at (A.actChart g) v y

/-- X_s = P_s ×_G Y, realized by the coordinates of a point in every
    principal frame, subject to the associated-bundle quotient law. -/
abbrev Fiber (t : S.carrier) :=
  {x : A.P t → Y.carrier // ∀ p q : A.P t, A.ratio p q • x q = x p}

abbrev Total := Σ t : S.carrier, A.Fiber t

abbrev projection (x : A.Total) : S.carrier := x.1

/-- The fiber identification i_p sends y to [p,y]. -/
def point (p : A.P s) : Y.carrier ≃ A.Fiber s where
  toFun y := ⟨fun q => A.ratio q p • y, by
    intro q r
    change A.ratio q r • (A.ratio r p • y) = A.ratio q p • y
    rw [← mul_smul, A.ratio_trans]⟩
  invFun x := x.val p
  left_inv := by
    intro y
    change A.ratio p p • y = y
    rw [A.ratio_self, one_smul]
  right_inv := by
    intro x
    apply Subtype.ext
    funext q
    exact x.property q p

theorem point_self (p : A.P s) (y : Y.carrier) : (A.point p y).val p = y :=
  (A.point p).symm_apply_apply y

theorem point_change (p q : A.P s) (y : Y.carrier) :
    A.point p (A.ratio p q • y) = A.point q y :=
  (A.point p).apply_symm_apply (A.point q y)

theorem point_shift (p : A.P s) (g : G.carrier) (y : Y.carrier) :
    A.point p (g • y) = A.point (A.shift p g) y := by
  simpa only [A.ratio_shift] using A.point_change p (A.shift p g) y

/-- Vertical tangent vectors, expressed in the fiber charts. Their
    transition maps are the derivatives of the fiber biholomorphisms. -/
def Vertical (x : A.Fiber s) : Submodule ℂ (A.P s → Y.model) where
  carrier := {w | ∀ p q : A.P s,
    w p = A.actionD (A.ratio p q) (x.val q) (w q)}
  zero_mem' := by
    intro p q
    exact (map_zero (A.actionD (A.ratio p q) (x.val q))).symm
  add_mem' := by
    intro v w hv hw p q
    change v p + w p = A.actionD (A.ratio p q) (x.val q) (v q + w q)
    rw [hv p q, hw p q, map_add]
  smul_mem' := by
    intro c v hv p q
    change c • v p = A.actionD (A.ratio p q) (x.val q) (c • v q)
    rw [hv p q, map_smul]

/-- The vertical differential of i_p, with inverse given by reading
    the p-coordinate of the tangent vector. -/
def di (p : A.P s) (y : Y.carrier) : Y.model ≃ₗ[ℂ] A.Vertical (A.point p y) where
  toFun w := ⟨fun q => A.actionD (A.ratio q p) y w, by
    intro q r
    change A.actionD (A.ratio q p) y w =
      A.actionD (A.ratio q r) (A.ratio r p • y) (A.actionD (A.ratio r p) y w)
    rw [← A.actionD_mul, A.ratio_trans]⟩
  invFun w := w.val p
  left_inv := by
    intro w
    change A.actionD (A.ratio p p) y w = w
    rw [A.ratio_self, A.actionD_one]
  right_inv := by
    intro w
    apply Subtype.ext
    funext q
    have h : w.val q = A.actionD (A.ratio q p) ((A.point p y).val p) (w.val p) :=
      w.property q p
    rw [A.point_self] at h
    exact h.symm
  map_add' := by
    intro v w
    apply Subtype.ext
    funext q
    exact map_add (A.actionD (A.ratio q p) y) v w
  map_smul' := by
    intro c v
    apply Subtype.ext
    funext q
    exact map_smul (A.actionD (A.ratio q p) y) c v

theorem di_in_frame (p q : A.P s) (y : Y.carrier) (v : Y.model) :
    (A.di p y v).val q =
      td 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (fun z => (A.point p z).val q) y v :=
  rfl

/-- E_s = P_s ×_G H⁰(Y,TY), with the pushforward representation written
    in its pointwise differential formula. -/
def Coeff (t : S.carrier) : Submodule ℂ (A.P t → HolFields Y) where
  carrier := {v | ∀ (p q : A.P t) (y : Y.carrier),
    (v p).val (A.ratio p q • y) = A.actionD (A.ratio p q) y ((v q).val y)}
  zero_mem' := by
    intro p q y
    exact (map_zero (A.actionD (A.ratio p q) y)).symm
  add_mem' := by
    intro v w hv hw p q y
    change (v p).val (A.ratio p q • y) + (w p).val (A.ratio p q • y) =
      A.actionD (A.ratio p q) y ((v q).val y + (w q).val y)
    rw [hv p q y, hw p q y, map_add]
  smul_mem' := by
    intro c v hv p q y
    change c • (v p).val (A.ratio p q • y) =
      A.actionD (A.ratio p q) y (c • (v q).val y)
    rw [hv p q y, map_smul]

/-- The frame identification v ↦ [p,v] is an isomorphism onto E_s. -/
def pack (p : A.P s) : HolFields Y ≃ₗ[ℂ] A.Coeff s where
  toFun v := ⟨fun q => pushField (A.actChart (A.ratio q p)) v, by
    intro q r z
    obtain ⟨y, rfl⟩ : ∃ y : Y.carrier, A.ratio r p • y = z :=
      ⟨(A.ratio r p)⁻¹ • z, smul_inv_smul _ _⟩
    change (pushField (A.actChart (A.ratio q p)) v).val
        (A.ratio q r • (A.ratio r p • y)) =
      A.actionD (A.ratio q r) (A.ratio r p • y)
        ((pushField (A.actChart (A.ratio r p)) v).val (A.ratio r p • y))
    rw [← mul_smul, A.ratio_trans, A.push_at, A.push_at,
      ← A.actionD_mul, A.ratio_trans]⟩
  invFun w := w.val p
  left_inv := by
    intro v
    apply Subtype.ext
    funext y
    change (pushField (A.actChart (A.ratio p p)) v).val y = v.val y
    rw [A.ratio_self]
    have h := A.push_at 1 v y
    rw [one_smul, A.actionD_one] at h
    exact h
  right_inv := by
    intro w
    apply Subtype.ext
    funext q
    apply Subtype.ext
    funext z
    obtain ⟨y, rfl⟩ : ∃ y : Y.carrier, A.ratio q p • y = z :=
      ⟨(A.ratio q p)⁻¹ • z, smul_inv_smul _ _⟩
    exact (A.push_at (A.ratio q p) (w.val p) y).trans (w.property q p y).symm
  map_add' := by
    intro v w
    apply Subtype.ext
    funext q
    exact map_add (pushField (A.actChart (A.ratio q p))) v w
  map_smul' := by
    intro c v
    apply Subtype.ext
    funext q
    exact map_smul (pushField (A.actChart (A.ratio q p))) c v

theorem pack_change (p q : A.P s) (v : HolFields Y) :
    A.pack p (pushField (A.actChart (A.ratio p q)) v) = A.pack q v :=
  (A.pack p).apply_symm_apply (A.pack q v)

theorem pack_shift (p : A.P s) (g : G.carrier) (v : HolFields Y) :
    A.pack p (pushField (A.actChart g) v) = A.pack (A.shift p g) v := by
  simpa only [A.ratio_shift] using A.pack_change p (A.shift p g) v

/-- Evaluation descends to the associated bundles by the pushforward law. -/
def pointEval (x : A.Fiber s) : A.Coeff s →ₗ[ℂ] A.Vertical x where
  toFun w := ⟨fun p => (w.val p).val (x.val p), by
    intro p q
    exact (congrArg (w.val p).val (x.property p q).symm).trans
      (w.property p q (x.val q))⟩
  map_add' := by
    intro v w
    rfl
  map_smul' := by
    intro c v
    rfl

theorem pointEval_pack (p : A.P s) (v : HolFields Y) (y : Y.carrier) :
    A.pointEval (A.point p y) (A.pack p v) = A.di p y (v.val y) := by
  apply Subtype.ext
  funext q
  exact A.push_at (A.ratio q p) v y

/-- Pointwise complex-linear forms, before imposing smoothness. -/
abbrev RawForms := (t : S.carrier) →
  (TangentSpace 𝓘(ℂ,S.model) t →ₗ[ℂ] A.Coeff t)

/-- Pointwise complex-linear maps out of the pullback of the base tangent. -/
abbrev RawMaps := (x : A.Total) →
  (TangentSpace 𝓘(ℂ,S.model) (A.projection x) →ₗ[ℂ] A.Vertical x.2)

def evaluation : A.RawForms →ₗ[ℂ] A.RawMaps where
  toFun alpha x := (A.pointEval x.2).comp (alpha x.1)
  map_add' := by
    intro alpha beta
    funext x
    apply LinearMap.ext
    intro u
    exact map_add (A.pointEval x.2) (alpha x.1 u) (beta x.1 u)
  map_smul' := by
    intro c alpha
    funext x
    apply LinearMap.ext
    intro u
    exact map_smul (A.pointEval x.2) c (alpha x.1 u)

/-- Pullback by i_p of the field obtained by fixing a base tangent vector.
    The inverse of the vertical differential reads the p-coordinate. -/
def fiberField (p : A.P s) (u : TangentSpace 𝓘(ℂ,S.model) s) :
    A.RawMaps →ₗ[ℂ] VectorFields Y where
  toFun phi y := (phi ⟨s, A.point p y⟩ u).val p
  map_add' := by
    intro phi psi
    rfl
  map_smul' := by
    intro c phi
    rfl

theorem field_eval (alpha : A.RawForms) (p : A.P s)
    (u : TangentSpace 𝓘(ℂ,S.model) s) :
    A.fiberField p u (A.evaluation alpha) = ((alpha s u).val p).val := by
  funext y
  exact congrArg ((alpha s u).val p).val (A.point_self p y)

/-- The fields recovered in two principal frames obey the pushforward
    transition equation. This proves descent of the recovered coefficients. -/
theorem field_transition (phi : A.RawMaps) (p q : A.P s)
    (u : TangentSpace 𝓘(ℂ,S.model) s) (y : Y.carrier) :
    A.fiberField p u phi (A.ratio p q • y) =
      A.actionD (A.ratio p q) y (A.fiberField q u phi y) := by
  let x := A.point q y
  let w : A.Vertical x := phi ⟨s, x⟩ u
  have h : w.val p = A.actionD (A.ratio p q) (x.val q) (w.val q) := w.property p q
  have hy : x.val q = y := A.point_self q y
  rw [hy] at h
  exact (congrArg (fun z : A.Fiber s => (phi ⟨s, z⟩ u).val p)
    (A.point_change p q y)).trans h

/-- Coefficients in the local principal frame and base tangent chart. -/
def formCoordinate (i b : S.carrier) (u z : S.model) :
    A.RawForms →ₗ[ℂ] HolFields Y where
  toFun alpha := (alpha (fromChart S b z) (frameVector S b z u)).val
    (A.frame i (fromChart S b z))
  map_add' := by
    intro alpha beta
    rfl
  map_smul' := by
    intro c alpha
    rfl

def mapCoordinate (i b : S.carrier) (u z : S.model) :
    A.RawMaps →ₗ[ℂ] VectorFields Y :=
  A.fiberField (A.frame i (fromChart S b z)) (frameVector S b z u)

theorem local_eval (alpha : A.RawForms) (i b : S.carrier) (u z : S.model) :
    A.mapCoordinate i b u z (A.evaluation alpha) =
      (A.formCoordinate i b u z alpha).val :=
  A.field_eval alpha (A.frame i (fromChart S b z)) (frameVector S b z u)

/-- A^{1,0}(S,E). Smoothness is tested on the scalar entries of the
    complex-linear maps in the base tangent and associated bundle frames. -/
def Forms : Submodule ℂ A.RawForms where
  carrier := {alpha | ∀ (i b : S.carrier), b ∈ (A.principal.chart i).baseSet →
    ∀ (u : S.model) (l : HolFields Y →ₗ[ℂ] ℂ),
      CS (origin S b) (fun z => l (A.formCoordinate i b u z alpha))}
  zero_mem' := by
    intro i b hb u l
    simp only [map_zero]
    exact cs_const (origin S b) 0
  add_mem' := by
    intro alpha beta h k i b hb u l
    simp only [map_add]
    exact cs_add (h i b hb u l) (k i b hb u l)
  smul_mem' := by
    intro c alpha h i b hb u l
    simp only [map_smul, smul_eq_mul]
    exact cs_mul (cs_const (origin S b) c) (h i b hb u l)

/-- Smooth complex-linear bundle maps f*TS → T_{X/S} with holomorphic
    restriction to each fiber for every fixed base tangent vector.
    Smoothness here is joint in the base and fiber chart variables. -/
def Maps : Submodule ℂ A.RawMaps where
  carrier := {phi |
    (∀ (t : S.carrier) (p : A.P t) (u : TangentSpace 𝓘(ℂ,S.model) t),
      A.fiberField p u phi ∈ HolFields Y) ∧
    ∀ (i b : S.carrier), b ∈ (A.principal.chart i).baseSet →
    ∀ (u : S.model) (y : Y.carrier) (l : Y.model →ₗ[ℂ] ℂ),
      CS (origin S b, origin Y y) (fun z : S.model × Y.model =>
        component Y y l z.2 (A.mapCoordinate i b u z.1 phi))}
  zero_mem' := by
    constructor
    · intro t p u
      rw [map_zero]
      exact (HolFields Y).zero_mem
    · intro i b hb u y l
      simp only [map_zero]
      exact cs_const (origin S b, origin Y y) 0
  add_mem' := by
    intro phi psi h k
    constructor
    · intro t p u
      rw [map_add]
      exact (HolFields Y).add_mem (h.1 t p u) (k.1 t p u)
    · intro i b hb u y l
      simp only [map_add]
      exact cs_add (h.2 i b hb u y l) (k.2 i b hb u y l)
  smul_mem' := by
    intro c phi h
    constructor
    · intro t p u
      rw [map_smul]
      exact (HolFields Y).smul_mem c (h.1 t p u)
    · intro i b hb u y l
      simp only [map_smul, smul_eq_mul]
      exact cs_mul (cs_const (origin S b, origin Y y) c) (h.2 i b hb u y l)

/-- Evaluation of smooth coefficient forms is jointly smooth and
    holomorphic in the fiber direction. -/
theorem evaluation_mem [FiniteDimensional ℂ (HolFields Y)] (alpha : A.Forms) :
    A.evaluation alpha.val ∈ A.Maps := by
  constructor
  · intro t p u
    rw [A.field_eval]
    exact ((alpha.val t u).val p).property
  · intro i b hb u y l
    simp only [A.local_eval]
    exact (coefficients_iff Y (origin S b)
      (fun z => A.formCoordinate i b u z alpha.val)).mp (alpha.property i b hb u) y l

/-- Pointwise recovery of the coefficient, using the field on the entire
    fiber. The transition identity supplies the associated bundle law. -/
def recoverAt (phi : A.Maps) (t : S.carrier) :
    TangentSpace 𝓘(ℂ,S.model) t →ₗ[ℂ] A.Coeff t where
  toFun u := ⟨fun p => ⟨A.fiberField p u phi.val, phi.property.1 t p u⟩, by
    intro p q y
    exact A.field_transition phi.val p q u y⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    funext p
    apply Subtype.ext
    funext y
    exact congrArg (fun w : A.Vertical (A.point p y) => w.val p)
      (map_add (phi.val ⟨t, A.point p y⟩) u v)
  map_smul' := by
    intro c u
    apply Subtype.ext
    funext p
    apply Subtype.ext
    funext y
    exact congrArg (fun w : A.Vertical (A.point p y) => w.val p)
      (map_smul (phi.val ⟨t, A.point p y⟩) c u)

def recover (phi : A.Maps) : A.RawForms := fun t => A.recoverAt phi t

/-- In every frame the reconstructed coefficients are smooth, by finite
    evaluation and its complex-linear left inverse. -/
theorem recover_mem [FiniteDimensional ℂ (HolFields Y)] (phi : A.Maps) :
    A.recover phi ∈ A.Forms := by
  intro i b hb u
  exact (coefficients_iff Y (origin S b)
    (fun z => A.formCoordinate i b u z (A.recover phi))).mpr (phi.property.2 i b hb u)

/-- The two constructions are inverse by pointwise evaluation. -/
def correspondence [FiniteDimensional ℂ (HolFields Y)] : A.Forms ≃ₗ[ℂ] A.Maps where
  toFun alpha := ⟨A.evaluation alpha.val, A.evaluation_mem alpha⟩
  invFun phi := ⟨A.recover phi, A.recover_mem phi⟩
  map_add' := by
    intro alpha beta
    exact Subtype.ext (map_add A.evaluation alpha.val beta.val)
  map_smul' := by
    intro c alpha
    exact Subtype.ext (map_smul A.evaluation c alpha.val)
  left_inv := by
    intro alpha
    apply Subtype.ext
    funext t
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext p
    apply Subtype.ext
    exact A.field_eval alpha.val p u
  right_inv := by
    intro phi
    apply Subtype.ext
    funext x
    rcases x with ⟨t, z⟩
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext p
    exact congrArg (fun y : A.Fiber t => (phi.val ⟨t, y⟩ u).val p)
      ((A.point p).apply_symm_apply z)

end BundleData

/-- The smooth coefficient lemma for the associated bundle in the proof
    of Corollary 2.36. The complex-linear bijection is evaluation. For
    every representative alpha_s(u) = [p,v], its value at [p,y] is
    (di_p)_y(v(y)). -/
theorem smoothFiberwiseFieldCoefficients
    {T S G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]
    (A : BundleData T S G Y) [FiniteDimensional ℂ (HolFields Y)] :
    ∃ L : A.Forms ≃ₗ[ℂ] A.Maps,
      ∀ (alpha : A.Forms) (s : S.carrier) (u : TangentSpace 𝓘(ℂ,S.model) s)
        (p : A.P s) (v : HolFields Y),
        alpha.val s u = A.pack p v →
        ∀ y : Y.carrier, (L alpha).val ⟨s, A.point p y⟩ u = A.di p y (v.val y) := by
  refine ⟨A.correspondence, ?_⟩
  intro alpha s u p v h y
  change A.pointEval (A.point p y) (alpha.val s u) = A.di p y (v.val y)
  rw [h]
  exact A.pointEval_pack p v y

end NzLean.ComplexGeometry.FiberwiseCoefficients

end
