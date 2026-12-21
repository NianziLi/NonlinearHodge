import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import NonlinearBKNMorphism.Geometry.AssociatedBundles.AdjointSheafAction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Lemma 2.35,
`lem:reductive_finite_split`, with `eq:tau0` and `eq:morphism_tau_hat`.

The parent is Lemma 2.35. The infinitesimal action and its quotient
are those of Lemma 2.28. The paper defines the infinitesimal action
using the velocity of exp(-tξ) acting on y. Its holomorphic tangent
coordinate is the complex differential of the orbit map applied to -ξ.
The characterization below checks this formula on every representative.

PaperGeometry.HolomorphicMonodromy supplies ComplexManifold with its
finite-dimensional complex model, charted space, complex manifold atlas,
Hausdorff topology and countable basis. There is no connectedness field.
The first two equivalences expose the group and action predicates of
Lemma 2.28. The final theorem takes the chart conditions explicitly.

We use the compact-complexification characterization of reductivity
immediately preceding the lemma. Haar averaging gives an intertwiner
for the compact real group. Uniqueness of complexification extends it
to the identity component by conjugating a direct sum representation
by a shear. Finite orbit averaging handles the other components.
The kernel of the resulting retraction is the invariant complement W.

The geometric data of arbitrary curve families, the moduli spaces and
the nonabelian Hodge comparison for Theorem 1.16, also numbered 6.32,
remain separate problems.
-/

noncomputable section

open Filter
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NzLean.Arithmetic.AssociatedTau
open scoped Manifold ContDiff Topology Classical BigOperators

namespace NzLean.ComplexGeometry.HolomorphicTau

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w

section Conventions

/-- The hypotheses on the group are precisely holomorphic multiplication
and holomorphic inversion in the imported complex manifold charts. -/
theorem group_chart_criterion (G : ComplexManifold.{u}) [Group G.carrier] :
    ComplexGroup G ↔
      HolTwo G G G (fun a b => a * b) ∧
      ∀ a c : G.carrier, a⁻¹ ∈ (frame G c).source →
        Regular G G a c (fun b => b⁻¹) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The action hypothesis is joint holomorphy on G × Y. -/
theorem action_chart_criterion (G Y : ComplexManifold.{u})
    [Group G.carrier] [MulAction G.carrier Y.carrier] :
    HolAction G Y ↔ HolTwo G Y Y (fun g y => g • y) := Iff.rfl

/-- The imported smooth morphism is characterized on quotient sections
by the descent equation of `eq:morphism_tau_hat`. This uses both the
factorization and the injectivity proved in Lemma 2.28. -/
theorem smooth_descent_iff {S G Y : ComplexManifold.{u}}
    [Group G.carrier] [MulAction G.carrier Y.carrier]
    {E Q : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Q] [ChartedSpace E Q]
    (B : SmoothPrincipal S G E Q) (hg : ComplexGroup G) (h : HolAction G Y)
    (U : TopologicalSpace.Opens S.carrier) :
    ∀ x A, tauHat B hg h U x = tau B hg h U A ↔ x = toEffective B h U A := by
  have sq := (lemma228 B hg h).2.2.2.2.2.2
  intro x A
  have e : tauHat B hg h U (toEffective B h U A) = tau B hg h U A :=
    DFunLike.congr_fun (sq.1 U) A
  exact ⟨fun hx => (sq.2.1 U) (hx.trans e.symm),
    fun hx => (congrArg (tauHat B hg h U) hx).trans e⟩

end Conventions

section Charts

variable {A B C : ComplexManifold.{u}}
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℂ D]

private theorem composeSmooth {E : Type u} {F : Type v} {H : Type w}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {x : E} {p : E → F} {q : F → H}
    (hp : ContDiffAt ℂ ∞ p x) (hq : ContDiffAt ℂ ∞ q (p x)) :
    ContDiffAt ℂ ∞ (q ∘ p) x :=
  hq.comp x hp

def ScalarAt (A : ComplexManifold.{u}) (a : A.carrier)
    (f : A.carrier → ℂ) : Prop :=
  ContDiffAt ℂ ∞ (fun z => f (back A a z)) (center A a)

def Param (A : ComplexManifold.{u}) (a : A.carrier)
    (p : D → A.carrier) (t : D) : Prop :=
  p t = a ∧ (∀ᶠ z in 𝓝 t, p z ∈ (frame A a).source) ∧
    ContDiffAt ℂ ∞ (fun z => frame A a (p z)) t

private theorem paramBack (A : ComplexManifold.{u}) (a : A.carrier) :
    Param A a (back A a) (center A a) := by
  have ht : ∀ᶠ z in 𝓝 (center A a), z ∈ (frame A a).target :=
    (frame A a).open_target.mem_nhds ((frame A a).map_source (here A a))
  refine ⟨back_center A a, ?_, ?_⟩
  · filter_upwards [ht] with z hz
    exact (frame A a).map_target hz
  · apply (contDiffAt_id : ContDiffAt ℂ ∞ (id : A.model → A.model)
        (center A a)).congr_of_eventuallyEq
    filter_upwards [ht] with z hz
    exact (frame A a).right_inv hz

private theorem paramConst (A : ComplexManifold.{u}) (a : A.carrier) (t : D) :
    Param A a (fun _ => a) t :=
  ⟨rfl, Eventually.of_forall (fun _ => here A a), contDiffAt_const⟩

private theorem paramMap {a : A.carrier} {p : D → A.carrier} {t : D}
    (hp : Param A a p t) {f : A.carrier → B.carrier}
    (hf : Regular A B a (f a) f) : Param B (f a) (fun z => f (p z)) t := by
  have e : frame A a (p t) = center A a := congrArg (fun y => frame A a y) hp.1
  have ht : Tendsto (fun z => frame A a (p z)) (𝓝 t) (𝓝 (center A a)) := by
    rw [← e]
    exact hp.2.2.continuousAt
  refine ⟨congrArg f hp.1, ?_, ?_⟩
  · filter_upwards [hp.2.1, ht.eventually hf.1] with z hz h
    have he : back A a (frame A a (p z)) = p z := (frame A a).left_inv hz
    change f (back A a (frame A a (p z))) ∈ (frame B (f a)).source at h
    rw [he] at h
    exact h
  · have hd : ContDiffAt ℂ ∞ (coord A B a (f a) f) (frame A a (p t)) := by
      rw [e]
      exact hf.2
    have hcomp := hd.comp t hp.2.2
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hp.2.1] with z hz
    have he : back A a (frame A a (p z)) = p z := (frame A a).left_inv hz
    change frame B (f a) (f (p z)) =
      frame B (f a) (f (back A a (frame A a (p z))))
    rw [he]

private theorem slices {f : A.carrier → B.carrier → C.carrier}
    (h : HolTwo A B C f) (a : A.carrier) (b : B.carrier) (c : C.carrier)
    (hc : f a b ∈ (frame C c).source) :
    Regular B C b c (fun y => f a y) ∧ Regular A C a c (fun x => f x b) := by
  have l : ContDiffAt ℂ ∞ (fun y : B.model => (center A a, y)) (center B b) := by
    fun_prop
  have r : ContDiffAt ℂ ∞ (fun x : A.model => (x, center B b)) (center A a) := by
    fun_prop
  have he := (h a b c hc).1
  have hd := (h a b c hc).2
  constructor
  · constructor
    · filter_upwards [l.continuousAt.eventually he] with z hz
      change f (back A a (center A a)) (back B b z) ∈ (frame C c).source at hz
      rw [back_center] at hz
      exact hz
    · have d := hd.comp (center B b) l
      change ContDiffAt ℂ ∞ (fun z => frame C c
        (f (back A a (center A a)) (back B b z))) (center B b) at d
      rw [back_center] at d
      exact d
  · constructor
    · filter_upwards [r.continuousAt.eventually he] with z hz
      change f (back A a z) (back B b (center B b)) ∈ (frame C c).source at hz
      rw [back_center] at hz
      exact hz
    · have d := hd.comp (center A a) r
      change ContDiffAt ℂ ∞ (fun z => frame C c
        (f (back A a z) (back B b (center B b)))) (center A a) at d
      rw [back_center] at d
      exact d

private theorem chainAux {a : A.carrier} {b : B.carrier} {c : C.carrier}
    {f : A.carrier → B.carrier} {g : B.carrier → C.carrier}
    (hf : Regular A B a b f)
    (hg : DifferentiableAt ℂ (coord B C b c g) (frame B b (f a))) :
    jac A C a c (g ∘ f) =
      (fderiv ℂ (coord B C b c g) (frame B b (f a))).comp (jac A B a b f) := by
  have e : coord A C a c (g ∘ f) =ᶠ[𝓝 (center A a)]
      coord B C b c g ∘ coord A B a b f := by
    filter_upwards [hf.1] with z hz
    have h : back B b (frame B b (f (back A a z))) = f (back A a z) :=
      (frame B b).left_inv hz
    change frame C c (g (f (back A a z))) =
      frame C c (g (back B b (frame B b (f (back A a z)))))
    rw [h]
  have m : coord A B a b f (center A a) = frame B b (f a) := by
    change frame B b (f (back A a (center A a))) = frame B b (f a)
    rw [back_center]
  have d : DifferentiableAt ℂ (coord B C b c g)
      (coord A B a b f (center A a)) := by
    rw [m]
    exact hg
  have k := fderiv_comp (center A a) d (hf.2.differentiableAt (by simp))
  rw [m] at k
  change fderiv ℂ (coord A C a c (g ∘ f)) (center A a) = _
  rw [e.fderiv_eq]
  exact k

private theorem chain {a : A.carrier} {b : B.carrier} {c : C.carrier}
    {f : A.carrier → B.carrier} {g : B.carrier → C.carrier}
    (hf : Regular A B a b f) (hg : Regular B C b c g) (hab : f a = b) :
    jac A C a c (g ∘ f) = (jac B C b c g).comp (jac A B a b f) := by
  have d : DifferentiableAt ℂ (coord B C b c g) (frame B b (f a)) := by
    rw [hab]
    exact hg.2.differentiableAt (by simp)
  have e := chainAux hf d
  rw [hab] at e
  exact e

private theorem jacId (A : ComplexManifold.{u}) (a : A.carrier) (v : A.model) :
    jac A A a a id v = v := by
  have e : coord A A a a id =ᶠ[𝓝 (center A a)] (id : A.model → A.model) := by
    filter_upwards [(frame A a).open_target.mem_nhds
      ((frame A a).map_source (here A a))] with z hz
    exact (frame A a).right_inv hz
  change fderiv ℂ (coord A A a a id) (center A a) v = v
  rw [e.fderiv_eq, fderiv_id]
  rfl

private theorem diffNear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E}
    (h : ContDiffAt ℂ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y := by
  have h1 : ContDiffAt ℂ 1 f x := h.of_le (by simp)
  have he : ∀ᶠ y in 𝓝 x, ContDiffAt ℂ 1 f y := h1.eventually (by simp)
  exact he.mono fun _ hy => hy.differentiableAt (by simp)

end Charts

section LinearAlgebra

variable {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private theorem dualEq {x y : V} (h : ∀ l : V →ₗ[ℂ] ℂ, l x = l y) : x = y := by
  let b := Module.Free.chooseBasis ℂ V
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  exact h (b.coord i)

private theorem expandScalar {ι : Type v} [Fintype ι] (b : Module.Basis ι ℂ V)
    (l : V →ₗ[ℂ] ℂ) (v : V) : l v = ∑ i, b.coord i v * l (b i) := by
  have h := congrArg l (b.sum_repr v)
  rw [map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  exact map_smul l (b.repr v i) (b i)

private theorem linearRetract (i : U →ₗ[ℂ] V) (hi : Function.Injective i) :
    ∃ p : V →ₗ[ℂ] U, ∀ u, p (i u) = u := by
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ V, IsCompl (LinearMap.range i) W :=
    Submodule.exists_isCompl _
  have dec (v : V) : ∃ u : U, v - i u ∈ W := by
    have hv : v ∈ LinearMap.range i ⊔ W := by simp [hW.sup_eq_top]
    obtain ⟨_, ⟨u, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨u, ?_⟩
    rw [show i u + w - i u = w by abel]
    exact hw
  have uniq (v : V) (x y : U) (hx : v - i x ∈ W) (hy : v - i y ∈ W) : x = y := by
    apply hi
    have hw : i x - i y ∈ W := by
      rw [show i x - i y = (v - i y) - (v - i x) by abel]
      exact W.sub_mem hy hx
    have hz : i x - i y ∈ LinearMap.range i ⊓ W :=
      ⟨⟨x - y, map_sub i x y⟩, hw⟩
    rw [hW.inf_eq_bot] at hz
    apply sub_eq_zero.mp
    simpa using hz
  let p (v : V) := Classical.choose (dec v)
  have hp (v : V) : v - i (p v) ∈ W := Classical.choose_spec (dec v)
  have hadd (v w : V) : p (v + w) = p v + p w := by
    apply uniq (v + w) _ _ (hp (v + w))
    rw [map_add, show v + w - (i (p v) + i (p w)) =
      (v - i (p v)) + (w - i (p w)) by abel]
    exact W.add_mem (hp v) (hp w)
  have hsmul (r : ℂ) (v : V) : p (r • v) = r • p v := by
    apply uniq (r • v) _ _ (hp (r • v))
    rw [map_smul, ← smul_sub]
    exact W.smul_mem r (hp v)
  refine ⟨{ toFun := p, map_add' := hadd, map_smul' := hsmul }, ?_⟩
  intro u
  exact uniq (i u) (p (i u)) u (hp (i u)) (by rw [sub_self]; exact W.zero_mem)

private theorem smoothSum {D : Type v} {E : Type u} {ι : Type w}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (p : ι → D → E) (x : D)
    (hp : ∀ i, ContDiffAt ℂ ∞ (p i) x) :
    ContDiffAt ℂ ∞ (fun z => ∑ i ∈ s, p i z) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

/-- A separating space of scalar tests suffices in finite dimension.
The evaluation map into its dual is injective. A linear left inverse
and a basis of the test space express every coefficient as a finite sum. -/
private theorem testSmooth [FiniteDimensional ℂ V]
    {D : Type v} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (f : D → V) (x : D)
    (h : ∀ a b : V, (∀ l : V →ₗ[ℂ] ℂ,
      ContDiffAt ℂ ∞ (fun z => l (f z)) x → l a = l b) → a = b)
    (l : V →ₗ[ℂ] ℂ) : ContDiffAt ℂ ∞ (fun z => l (f z)) x := by
  let C : Submodule ℂ (V →ₗ[ℂ] ℂ) :=
    { carrier := {m | ContDiffAt ℂ ∞ (fun z => m (f z)) x}
      zero_mem' := by
        exact (contDiffAt_const : ContDiffAt ℂ ∞ (fun _ : D => (0 : ℂ)) x)
      add_mem' := by
        intro a b ha hb
        have da : ContDiffAt ℂ ∞ (fun z => a (f z)) x := ha
        have db : ContDiffAt ℂ ∞ (fun z => b (f z)) x := hb
        exact da.add db
      smul_mem' := by
        intro r a ha
        have dr : ContDiffAt ℂ ∞ (fun _ : D => r) x := contDiffAt_const
        have da : ContDiffAt ℂ ∞ (fun z => a (f z)) x := ha
        exact dr.mul da }
  let a : V →ₗ[ℂ] (C →ₗ[ℂ] ℂ) :=
    { toFun := fun v =>
        { toFun := fun m => m.val v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro m
        exact map_add m.val v w
      map_smul' := by
        intro r v
        apply LinearMap.ext
        intro m
        exact map_smul m.val r v }
  have ha : Function.Injective a := by
    intro v w e
    apply h v w
    intro m hm
    exact DFunLike.congr_fun e (⟨m, hm⟩ : C)
  obtain ⟨p, hp⟩ := linearRetract a ha
  let b := Module.finBasis ℂ C
  have repr (v : V) : a v = ∑ i, (b i).val v • b.coord i := by
    apply LinearMap.ext
    intro m
    rw [LinearMap.sum_apply]
    refine (expandScalar b (a v) m).trans (Finset.sum_congr rfl ?_)
    intro i _
    exact mul_comm (b.coord i m) ((b i).val v)
  have formula (v : V) : l v = ∑ i, (b i).val v * l (p (b.coord i)) := by
    calc
      l v = l (p (a v)) := congrArg l (hp v).symm
      _ = _ := by
        rw [repr v]
        simp only [map_sum, map_smul, smul_eq_mul]
  have e : (fun z => l (f z)) =
      fun z => ∑ i, (b i).val (f z) * l (p (b.coord i)) :=
    funext fun z => formula (f z)
  rw [e]
  refine smoothSum Finset.univ
    (fun i z => (b i).val (f z) * l (p (b.coord i))) x ?_
  intro i
  have hi : ContDiffAt ℂ ∞ (fun z => (b i).val (f z)) x := (b i).property
  exact hi.mul contDiffAt_const

private theorem smoothOfCoordinates {D : Type v} {E : Type u}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : D → E) (x : D)
    (h : ∀ l : E →ₗ[ℂ] ℂ, ContDiffAt ℂ ∞ (fun z => l (f z)) x) :
    ContDiffAt ℂ ∞ f x := by
  let b := Module.finBasis ℂ E
  let p (i : Fin (Module.finrank ℂ E)) (z : D) := b.coord i (f z) • b i
  have hp (i : Fin (Module.finrank ℂ E)) : ContDiffAt ℂ ∞ (p i) x := by
    have hc : ContDiffAt ℂ ∞ (fun _ : D => b i) x := contDiffAt_const
    exact (h (b.coord i)).smul hc
  have e : f = fun z => ∑ i, p i z := by
    funext z
    exact (b.sum_repr (f z)).symm
  rw [e]
  exact smoothSum Finset.univ p x hp

end LinearAlgebra

section Fields

variable {Y : ComplexManifold.{u}}

def fieldValue (Y : ComplexManifold.{u}) (y : Y.carrier) : H0 Y →ₗ[ℂ] Y.model where
  toFun v := v.val y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fieldCoordinate (Y : ComplexManifold.{u}) (c : Y.carrier) (z : Y.model) :
    H0 Y →ₗ[ℂ] Y.model :=
  (jac Y Y (back Y c z) c id).toLinearMap.comp (fieldValue Y (back Y c z))

private theorem detect [FiniteDimensional ℂ (H0 Y)]
    {D : Type v} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (f : D → H0 Y) (x : D)
    (hf : ∀ y, ContDiffAt ℂ ∞ (fun z => (f z).val y) x)
    (l : H0 Y →ₗ[ℂ] ℂ) : ContDiffAt ℂ ∞ (fun z => l (f z)) x := by
  refine testSmooth f x ?_ l
  intro v w e
  apply Subtype.ext
  funext y
  apply dualEq
  intro m
  let mc : Y.model →L[ℂ] ℂ := ⟨m, m.continuous_of_finiteDimensional⟩
  have hd : ContDiffAt ℂ ∞ mc ((f x).val y) := mc.contDiff.contDiffAt
  have hc := composeSmooth (p := fun z : D => (f z).val y)
    (q := fun a : Y.model => mc a) (hf y) hd
  exact e (m.comp (fieldValue Y y)) hc

/-- Restricting a jointly holomorphic vertical field to a fiber gives a
holomorphic section of its tangent bundle. -/
theorem verticalSlice {S : ComplexManifold.{u}} (s : S.carrier)
    (V : S.carrier → Y.carrier → Y.model)
    (hs : ∀ c : Y.carrier, ContDiffAt ℂ ∞
      (fun z : S.model × Y.model => jac Y Y (back Y c z.2) c id
        (V (back S s z.1) (back Y c z.2))) (center S s, center Y c)) :
    V s ∈ H0 Y := by
  intro c
  have a : ContDiffAt ℂ ∞ (fun z : Y.model => (center S s, z)) (center Y c) := by
    fun_prop
  have d := (hs c).comp (center Y c) a
  change ContDiffAt ℂ ∞ (fun z => jac Y Y (back Y c z) c id
    (V (back S s (center S s)) (back Y c z))) (center Y c) at d
  rw [back_center] at d
  exact d

/-- In a product chart the analytic direct image consists exactly of
holomorphic families of sections of TY. -/
theorem joint_iff {S : ComplexManifold.{u}} [FiniteDimensional ℂ (H0 Y)]
    (s : S.carrier) (F : S.carrier → H0 Y) :
    (∀ l : H0 Y →ₗ[ℂ] ℂ, ScalarAt S s (fun t => l (F t))) ↔
      ∀ c : Y.carrier, ContDiffAt ℂ ∞
        (fun z : S.model × Y.model => fieldCoordinate Y c z.2 (F (back S s z.1)))
        (center S s, center Y c) := by
  constructor
  · intro h c
    let b := Module.finBasis ℂ (H0 Y)
    let x := (center S s, center Y c)
    let pieces (i : Fin (Module.finrank ℂ (H0 Y))) (z : S.model × Y.model) :=
      b.coord i (F (back S s z.1)) • fieldCoordinate Y c z.2 (b i)
    have hp (i : Fin (Module.finrank ℂ (H0 Y))) : ContDiffAt ℂ ∞ (pieces i) x := by
      have d : ContDiffAt ℂ ∞ (fun z => b.coord i (F (back S s z))) (center S s) :=
        h (b.coord i)
      have e : ContDiffAt ℂ ∞ (fun z => fieldCoordinate Y c z (b i)) (center Y c) :=
        (b i).property c
      have a : ContDiffAt ℂ ∞ (fun z : S.model × Y.model => z.1) x := by fun_prop
      have q : ContDiffAt ℂ ∞ (fun z : S.model × Y.model => z.2) x := by fun_prop
      exact (d.comp x a).smul (e.comp x q)
    have he : (fun z : S.model × Y.model =>
        fieldCoordinate Y c z.2 (F (back S s z.1))) = fun z => ∑ i, pieces i z := by
      funext z
      have e := congrArg (fieldCoordinate Y c z.2) (b.sum_repr (F (back S s z.1)))
      rw [map_sum] at e
      refine e.symm.trans (Finset.sum_congr rfl ?_)
      intro i _
      exact map_smul (fieldCoordinate Y c z.2) (b.repr (F (back S s z.1)) i) (b i)
    rw [he]
    exact smoothSum Finset.univ pieces x hp
  · intro h l
    refine detect (fun z => F (back S s z)) (center S s) ?_ l
    intro c
    have a : ContDiffAt ℂ ∞ (fun z : S.model => (z, center Y c)) (center S s) := by
      fun_prop
    have d := (h c).comp (center S s) a
    have e (v : H0 Y) : fieldCoordinate Y c (center Y c) v = v.val c := by
      change jac Y Y (back Y c (center Y c)) c id (v.val (back Y c (center Y c))) = _
      rw [back_center, jacId]
    change ContDiffAt ℂ ∞ (fun z => fieldCoordinate Y c (center Y c)
      (F (back S s z))) (center S s) at d
    simp only [e] at d
    exact d

end Fields

section Action

variable {G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]

private theorem actReg (h : HolAction G Y) (g : G.carrier) (y : Y.carrier) :
    Regular Y Y y (g • y) (fun z => g • z) :=
  (slices h g y (g • y) (here Y (g • y))).1

private theorem idReg (h : HolAction G Y) (y c : Y.carrier)
    (hy : y ∈ (frame Y c).source) : Regular Y Y y c id := by
  have e : Regular Y Y y c (fun z => (1 : G.carrier) • z) :=
    (slices h (1 : G.carrier) y c (by simpa only [one_smul] using hy)).1
  have he : (fun z : Y.carrier => (1 : G.carrier) • z) = id :=
    funext fun z => one_smul G.carrier z
  rw [he] at e
  exact e

private theorem changeVector (h : HolAction G Y) (g : G.carrier)
    (y b c : Y.carrier) (hb : y ∈ (frame Y b).source)
    (hc : g • y ∈ (frame Y c).source)
    (d : DifferentiableAt ℂ (coord Y Y b c (fun z => g • z)) (frame Y b y))
    (v : Y.model) :
    jac Y Y (g • y) c id (leftDerivative G Y g y v) =
      fderiv ℂ (coord Y Y b c (fun z => g • z)) (frame Y b y) (jac Y Y y b id v) := by
  have a := chain (actReg h g y) (idReg h (g • y) c hc) rfl
  have e := chainAux (idReg h y b hb) d
  exact congrArg (fun L : Y.model →L[ℂ] Y.model => L v) (a.symm.trans e)

private theorem smoothTransport (h : HolAction G Y) (v : H0 Y)
    {D : Type v} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {t : D} {g : G.carrier} {y : Y.carrier} {a : D → G.carrier} {b : D → Y.carrier}
    (ha : Param G g a t) (hb : Param Y y b t) (c : Y.carrier)
    (hc : g • y ∈ (frame Y c).source) :
    ContDiffAt ℂ ∞ (fun z => jac Y Y (a z • b z) c id
      (leftDerivative G Y (a z) (b z) (v.val (b z)))) t := by
  let r (z : D) := frame G g (a z)
  let q (z : D) := frame Y y (b z)
  let F : G.model → Y.model → Y.model := fun x w =>
    frame Y c (back G g x • back Y y w)
  have dr : ContDiffAt ℂ ∞ r t := ha.2.2
  have dq : ContDiffAt ℂ ∞ q t := hb.2.2
  have hd : ContDiffAt ℂ ∞ (Function.uncurry F) (r t, q t) := by
    dsimp only [r, q]
    rw [ha.1, hb.1]
    exact (h g y c hc).2
  have hm : ∀ᶠ z in 𝓝 (r t, q t),
      back G g z.1 • back Y y z.2 ∈ (frame Y c).source := by
    dsimp only [r, q]
    rw [ha.1, hb.1]
    exact (h g y c hc).1
  have hfst : ContDiffAt ℂ ∞ (fun z : D × Y.model => z.1) (t, q t) := by fun_prop
  have hsnd : ContDiffAt ℂ ∞ (fun z : D × Y.model => z.2) (t, q t) := by fun_prop
  have drfst := composeSmooth (p := fun z : D × Y.model => z.1) (q := r) hfst dr
  have hprod : ContDiffAt ℂ ∞ (fun z : D × Y.model => (r z.1, z.2)) (t, q t) := by
    first
    | exact drfst.prodMk hsnd
    | exact drfst.prod hsnd
  have hcF := composeSmooth (p := fun z : D × Y.model => (r z.1, z.2))
    (q := Function.uncurry F) hprod hd
  have hF : ContDiffAt ℂ ∞ (Function.uncurry (fun z => F (r z))) (t, q t) := hcF
  have df : ContDiffAt ℂ ∞ (fun z => fderiv ℂ (F (r z)) (q z)) t := by
    first
    | exact hF.fderiv dq (by simp)
    | exact hF.fderiv (by simp) dq
  have dv : ContDiffAt ℂ ∞ (fun w => fieldCoordinate Y y w v) (q t) := by
    dsimp only [q]
    rw [hb.1]
    exact v.property y
  have hp : Tendsto (fun z => (r z, q z)) (𝓝 t) (𝓝 (r t, q t)) := by
    first
    | exact (dr.prodMk dq).continuousAt
    | exact (dr.prod dq).continuousAt
  have dval := composeSmooth (p := q) (q := fun w => fieldCoordinate Y y w v) dq dv
  apply (df.clm_apply dval).congr_of_eventuallyEq
  filter_upwards [ha.2.1, hb.2.1, hp.eventually hm, hp.eventually (diffNear hd)]
    with z haz hbz hcz hdz
  have eg : back G g (r z) = a z := (frame G g).left_inv haz
  have ey : back Y y (q z) = b z := (frame Y y).left_inv hbz
  change back G g (r z) • back Y y (q z) ∈ (frame Y c).source at hcz
  rw [eg, ey] at hcz
  change DifferentiableAt ℂ (Function.uncurry F) (r z, q z) at hdz
  have ins : DifferentiableAt ℂ (fun w : Y.model => (r z, w)) (q z) := by fun_prop
  have d0 := hdz.comp (q z) ins
  have d : DifferentiableAt ℂ (F (r z)) (q z) := d0
  have ef : F (r z) = coord Y Y y c (fun w => a z • w) := by
    funext w
    change frame Y c (back G g (r z) • back Y y w) =
      frame Y c (a z • back Y y w)
    rw [eg]
  rw [ef] at d
  have ev : fieldCoordinate Y y (q z) v = jac Y Y (b z) y id (v.val (b z)) := by
    change jac Y Y (back Y y (q z)) y id (v.val (back Y y (q z))) = _
    rw [ey]
  change jac Y Y (a z • b z) c id
      (leftDerivative G Y (a z) (b z) (v.val (b z))) =
      fderiv ℂ (F (r z)) (q z) (fieldCoordinate Y y (q z) v)
  rw [ef, ev]
  exact changeVector h (a z) (b z) y c hbz hcz d (v.val (b z))

private theorem pushMem (h : HolAction G Y) (g : G.carrier) (v : H0 Y) :
    (fun y => leftDerivative G Y g (g⁻¹ • y) (v.val (g⁻¹ • y))) ∈ H0 Y := by
  intro c
  have a := paramConst G g (center Y c)
  have b := paramMap (paramBack Y c) (actReg h g⁻¹ c)
  have e := smoothTransport h v a b c (by simpa only [smul_inv_smul] using here Y c)
  simp only [smul_inv_smul] at e
  exact e

/-- Pushforward by the differential of the action on Y. -/
def moveFields (h : HolAction G Y) (g : G.carrier) : H0 Y →ₗ[ℂ] H0 Y where
  toFun v := ⟨fun y => leftDerivative G Y g (g⁻¹ • y) (v.val (g⁻¹ • y)), pushMem h g v⟩
  map_add' := by
    intro v w
    apply Subtype.ext
    funext y
    exact map_add (leftDerivative G Y g (g⁻¹ • y)) (v.val (g⁻¹ • y)) (w.val (g⁻¹ • y))
  map_smul' := by
    intro r v
    apply Subtype.ext
    funext y
    exact map_smul (leftDerivative G Y g (g⁻¹ • y)) r (v.val (g⁻¹ • y))

private theorem moveEval (h : HolAction G Y) (g : G.carrier) (v : H0 Y) (y : Y.carrier) :
    (moveFields h g v).val (g • y) = leftDerivative G Y g y (v.val y) := by
  change leftDerivative G Y g (g⁻¹ • (g • y)) (v.val (g⁻¹ • (g • y))) = _
  rw [inv_smul_smul]

private theorem moveOne (h : HolAction G Y) (v : H0 Y) : moveFields h 1 v = v := by
  apply Subtype.ext
  funext y
  have e := moveEval h (1 : G.carrier) v y
  simp only [leftDerivative, one_smul] at e
  exact e.trans (jacId Y y _)

private theorem moveMul (h : HolAction G Y) (g k : G.carrier) (v : H0 Y) :
    moveFields h (g * k) v = moveFields h g (moveFields h k v) := by
  apply Subtype.ext
  funext z
  obtain ⟨y, rfl⟩ : ∃ y : Y.carrier, (g * k) • y = z :=
    ⟨(g * k)⁻¹ • z, smul_inv_smul _ _⟩
  rw [moveEval, mul_smul g k y, moveEval, moveEval]
  have d := chain (actReg h k y) (actReg h g (k • y)) rfl
  have e : (fun z : Y.carrier => g • z) ∘ (fun z : Y.carrier => k • z) =
      fun z => (g * k) • z := by
    funext z
    exact (mul_smul g k z).symm
  rw [e] at d
  unfold leftDerivative
  rw [mul_smul g k y]
  exact congrArg (fun L : Y.model →L[ℂ] Y.model => L (v.val y)) d

private theorem moveTau (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) (ξ : G.model) :
    moveFields h g (tau0 h ξ) = tau0 h (adjoint G g ξ) := by
  apply Subtype.ext
  funext z
  have e := equivariant hg h g ξ (g⁻¹ • z)
  rw [smul_inv_smul] at e
  exact e.symm

private theorem moveHol (hg : ComplexGroup G) (h : HolAction G Y)
    [FiniteDimensional ℂ (H0 Y)] (g : G.carrier) (v : H0 Y) (l : H0 Y →ₗ[ℂ] ℂ) :
    ScalarAt G g (fun k => l (moveFields h k v)) := by
  refine detect (fun z => moveFields h (back G g z) v) (center G g) ?_ l
  intro y
  have hi : Regular G G g g⁻¹ (fun k => k⁻¹) := hg.2 g g⁻¹ (here G _)
  have ho : Regular G Y g⁻¹ (g⁻¹ • y) (fun k => k • y) :=
    (slices h g⁻¹ y _ (here Y _)).2
  have a := paramBack G g
  have ai := paramMap (B := G) (f := fun k : G.carrier => k⁻¹) a hi
  have b := paramMap (B := Y) (f := fun k : G.carrier => k • y) ai ho
  have e := smoothTransport h v a b y (by simpa only [smul_inv_smul] using here Y y)
  simp only [smul_inv_smul, jacId] at e
  exact e

end Action

/-! Lie group charts with open coordinate images, smooth overlap maps
and smooth group operations. -/

structure LieCharts (𝕜 : Type) [NontriviallyNormedField 𝕜]
    (E H : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Group H] where
  source : H → Set H
  read : H → H → E
  put : H → E → H
  center_mem : ∀ i, i ∈ source i
  left : ∀ i x, x ∈ source i → put i (read i x) = x
  localRight : ∀ i x, x ∈ source i →
    ∀ᶠ z in 𝓝 (read i x), put i z ∈ source i ∧ read i (put i z) = z
  transition : ∀ i j x, x ∈ source i → x ∈ source j →
    (∀ᶠ z in 𝓝 (read i x), put i z ∈ source j) ∧
    ContDiffAt 𝕜 ∞ (fun z => read j (put i z)) (read i x)
  product : ∀ i j k x y, x ∈ source i → y ∈ source j → x * y ∈ source k →
    (∀ᶠ z in 𝓝 (read i x, read j y), put i z.1 * put j z.2 ∈ source k) ∧
    ContDiffAt 𝕜 ∞ (fun z : E × E => read k (put i z.1 * put j z.2))
      (read i x, read j y)
  inversion : ∀ i j x, x ∈ source i → x⁻¹ ∈ source j →
    (∀ᶠ z in 𝓝 (read i x), (put i z)⁻¹ ∈ source j) ∧
    ContDiffAt 𝕜 ∞ (fun z => read j ((put i z)⁻¹)) (read i x)

section UnitsCharts

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private def packUnit (z : A) : Aˣ := if h : IsUnit z then h.unit else 1

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private theorem packUnit_val {z : A} (hz : IsUnit z) : (packUnit z).val = z := by
  rw [packUnit, dite_eq_left hz]
  exact hz.unit_spec

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private theorem packUnit_unit (a : Aˣ) : packUnit a.val = a :=
  Units.ext (packUnit_val a.isUnit)

private theorem inverseRegular (a : Aˣ) :
    ContDiffAt ℂ ∞ (Ring.inverse : A → A) a.val := by
  apply contDiffAt_ringInverse

omit [NormedAlgebra ℂ A] in
private theorem unitsNear (a : Aˣ) : ∀ᶠ z in 𝓝 a.val, IsUnit z := by
  have ho : IsOpen {z : A | IsUnit z} := Units.isOpen
  exact ho.mem_nhds a.isUnit

private theorem packSmooth (a : Aˣ) :
    ContDiffAt ℂ ∞ (fun z : A => (packUnit z).val) a.val := by
  apply (contDiffAt_id : ContDiffAt ℂ ∞ (id : A → A) a.val).congr_of_eventuallyEq
  filter_upwards [unitsNear a] with z hz
  exact packUnit_val hz

/-- The open chart of the group of units of a complete normed algebra.
For endomorphisms this is the usual complex Lie group GL(W). -/
private def unitAtlas (A : Type u) [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] : LieCharts ℂ A Aˣ where
  source _ := Set.univ
  read _ a := a.val
  put _ := packUnit
  center_mem _ := Set.mem_univ _
  left _ x _ := packUnit_unit x
  localRight := by
    intro i x hx
    filter_upwards [unitsNear x] with z hz
    exact ⟨Set.mem_univ _, packUnit_val hz⟩
  transition := by
    intro i j x hx hy
    exact ⟨Eventually.of_forall (fun _ => Set.mem_univ _), packSmooth x⟩
  product := by
    intro i j k x y hx hy hxy
    refine ⟨Eventually.of_forall (fun _ => Set.mem_univ _), ?_⟩
    have p : ContDiffAt ℂ ∞ (fun z : A × A => z.1) (x.val, y.val) := by fun_prop
    have q : ContDiffAt ℂ ∞ (fun z : A × A => z.2) (x.val, y.val) := by fun_prop
    have dx := (packSmooth x).comp (x.val, y.val) p
    have dy := (packSmooth y).comp (x.val, y.val) q
    have dxy := dx.mul dy
    exact dxy
  inversion := by
    intro i j x hx hy
    refine ⟨Eventually.of_forall (fun _ => Set.mem_univ _), ?_⟩
    change ContDiffAt ℂ ∞ (fun z : A => ((packUnit z)⁻¹).val) x.val
    apply (inverseRegular x).congr_of_eventuallyEq
    filter_upwards [unitsNear x] with z hz
    obtain ⟨a, rfl⟩ := hz
    rw [packUnit_unit]
    simp

end UnitsCharts

/-- Holomorphy on the identity component in the charts restricted from G.
The extension off the component supplies values for chart expressions. -/
def HolomorphicHom (G : ComplexManifold.{u}) [Group G.carrier]
    (N : Subgroup G.carrier) {E H : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Group H]
    (C : LieCharts ℂ E H) (f : N →* H) : Prop :=
  ∃ F : G.carrier → H, (∀ n : N, F n.val = f n) ∧
    ∀ n : N,
      (∀ᶠ z in 𝓝 (center G n.val), F (back G n.val z) ∈ C.source (f n)) ∧
      ContDiffAt ℂ ∞ (fun z => C.read (f n) (F (back G n.val z))) (center G n.val)

/-- Continuity in the topology determined by the target charts. -/
def ContinuousHom {K E H : Type u} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Group H]
    (C : LieCharts ℂ E H) (f : K →* H) : Prop :=
  ∀ k, (∀ᶠ x in 𝓝 k, f x ∈ C.source (f k)) ∧
    ContinuousAt (fun x => C.read (f k) (f x)) k

/-- The universal property of complexification. Restriction along j is a
bijection from holomorphic homomorphisms to continuous homomorphisms
for every finite-dimensional complex Lie group target. -/
def IsComplexification (G : ComplexManifold.{u}) [Group G.carrier]
    (N : Subgroup G.carrier) {K : Type u} [Group K] [TopologicalSpace K]
    (j : K →* N) : Prop :=
  Continuous j ∧
    ∀ (E H : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] [Group H] (C : LieCharts ℂ E H),
      Set.BijOn (fun f : N →* H => f.comp j)
        {f : N →* H | HolomorphicHom G N C f}
        {k : K →* H | ContinuousHom C k}

/-- A compact real Lie group with its complexification morphism.
The compatibility of the chart topology and the compact topology
allows Haar integration on the same group. -/
structure CompactComplexification (G : ComplexManifold.{u}) [Group G.carrier]
    (N : Subgroup G.carrier) where
  K : Type u
  [grp : Group K]
  [topology : TopologicalSpace K]
  [hausdorff : T2Space K]
  [compact : CompactSpace K]
  [topGroup : IsTopologicalGroup K]
  model : Type u
  [normed : NormedAddCommGroup model]
  [realSpace : NormedSpace ℝ model]
  [finite : FiniteDimensional ℝ model]
  charts : LieCharts ℝ model K
  chart_open : ∀ i, IsOpen (charts.source i)
  chart_cont : ∀ i x, x ∈ charts.source i →
    ContinuousAt (charts.read i) x ∧ ContinuousAt (charts.put i) (charts.read i x)
  j : K →* N
  universal : IsComplexification G N j

/-- Reductivity in the compact-complexification formulation of the paper.
Finiteness of the component group is expressed by finitely many coset
representatives of the identity component. -/
def Reductive (G : ComplexManifold.{u}) [Group G.carrier] : Prop :=
  ∃ N : Subgroup G.carrier, (N : Set G.carrier) = connectedComponent (1 : G.carrier) ∧
    (∃ D : Finset G.carrier, ∀ g : G.carrier, ∃ d ∈ D, ∃ n ∈ N, g = d * n) ∧
    Nonempty (CompactComplexification G N)

/-- A complex representation with holomorphic matrix coefficients. -/
structure HolRep (G : ComplexManifold.{u}) [Group G.carrier]
    (V : Type u) [AddCommGroup V] [Module ℂ V] where
  act : G.carrier → V →ₗ[ℂ] V
  atOne : ∀ v, act 1 v = v
  atMul : ∀ g k v, act (g * k) v = act g (act k v)
  hol : ∀ g v (l : V →ₗ[ℂ] ℂ), ScalarAt G g (fun k => l (act k v))

section Representations

variable {G : ComplexManifold.{u}} [Group G.carrier]
variable {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def Intertwines (R : HolRep G U) (T : HolRep G V) (i : U →ₗ[ℂ] V) : Prop :=
  ∀ g u, i (R.act g u) = T.act g (i u)

private theorem coeffContinuous (T : HolRep G V) (v : V) (l : V →ₗ[ℂ] ℂ) :
    Continuous (fun g => l (T.act g v)) := by
  rw [continuous_iff_continuousAt]
  intro g
  let f := fun k => l (T.act k v)
  have d : ContDiffAt ℂ ∞ (fun z => f (back G g z)) (center G g) := T.hol g v l
  have hc : Tendsto (fun k => frame G g k) (𝓝 g) (𝓝 (center G g)) :=
    (frame G g).continuousAt (here G g)
  have hd : Tendsto (fun z => f (back G g z)) (𝓝 (center G g))
      (𝓝 (f (back G g (center G g)))) := d.continuousAt
  have ht := hd.comp hc
  rw [back_center] at ht
  change Tendsto f (𝓝 g) (𝓝 (f g))
  apply ht.congr'
  filter_upwards [(frame G g).open_source.mem_nhds (here G g)] with k hk
  exact congrArg f ((frame G g).left_inv hk)

private theorem continuousPairing [FiniteDimensional ℂ V] {X : Type u}
    [TopologicalSpace X] (L : X → V →ₗ[ℂ] ℂ) (a : X → V)
    (hL : ∀ v, Continuous (fun x => L x v))
    (ha : ∀ l : V →ₗ[ℂ] ℂ, Continuous (fun x => l (a x))) :
    Continuous (fun x => L x (a x)) := by
  let b := Module.finBasis ℂ V
  let f (i : Fin (Module.finrank ℂ V)) (x : X) := b.coord i (a x) * L x (b i)
  have hf (i : Fin (Module.finrank ℂ V)) : Continuous (f i) :=
    (ha (b.coord i)).mul (hL (b i))
  have hs (s : Finset (Fin (Module.finrank ℂ V))) :
      Continuous (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  have e : (fun x => L x (a x)) = fun x => ∑ i, f i x :=
    funext fun x => expandScalar b (L x) (a x)
  rw [e]
  exact hs Finset.univ

private def translate (R : HolRep G U) (T : HolRep G V) (g : G.carrier)
    (p : V →ₗ[ℂ] U) : V →ₗ[ℂ] U :=
  (R.act g).comp (p.comp (T.act g⁻¹))

private theorem translateOne (R : HolRep G U) (T : HolRep G V) (p : V →ₗ[ℂ] U) :
    translate R T 1 p = p := by
  apply LinearMap.ext
  intro v
  simp only [translate, LinearMap.comp_apply, inv_one, R.atOne, T.atOne]

private theorem translateMul (R : HolRep G U) (T : HolRep G V) (g k : G.carrier)
    (p : V →ₗ[ℂ] U) :
    translate R T (g * k) p = translate R T g (translate R T k p) := by
  apply LinearMap.ext
  intro v
  simp only [translate, LinearMap.comp_apply, mul_inv_rev, R.atMul, T.atMul]

private theorem translateEval (R : HolRep G U) (T : HolRep G V) (g : G.carrier)
    (p : V →ₗ[ℂ] U) (v : V) :
    translate R T g p (T.act g v) = R.act g (p v) := by
  change R.act g (p (T.act g⁻¹ (T.act g v))) = _
  rw [← T.atMul, inv_mul_cancel, T.atOne]

private theorem translateLeft (R : HolRep G U) (T : HolRep G V)
    (i : U →ₗ[ℂ] V) (hi : Intertwines R T i) (p : V →ₗ[ℂ] U)
    (hp : ∀ u, p (i u) = u) (g : G.carrier) (u : U) :
    translate R T g p (i u) = u := by
  change R.act g (p (T.act g⁻¹ (i u))) = u
  rw [← hi g⁻¹ u, hp, ← R.atMul, mul_inv_cancel, R.atOne]

end Representations

section UniversalProperty

variable {G : ComplexManifold.{u}} [Group G.carrier]
variable {K : Type u} [Group K] [TopologicalSpace K]
variable {N : Subgroup G.carrier} {j : K →* N}
variable {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

private theorem finiteOperators (W : Type u) [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (W →L[ℂ] W) := by
  let a : (W →L[ℂ] W) →ₗ[ℂ] (W →ₗ[ℂ] W) :=
    { toFun := fun L => L.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective a
  intro L M h
  apply ContinuousLinearMap.ext
  intro w
  exact DFunLike.congr_fun h w

private def repOp (e : V ≃ₗ[ℂ] W) (T : HolRep G V) (g : G.carrier) : W →L[ℂ] W :=
  let L := e.toLinearMap.comp ((T.act g).comp e.symm.toLinearMap)
  ⟨L, L.continuous_of_finiteDimensional⟩

private theorem repOp_apply (e : V ≃ₗ[ℂ] W) (T : HolRep G V) (g : G.carrier) (w : W) :
    repOp e T g w = e (T.act g (e.symm w)) := rfl

private theorem repOp_one (e : V ≃ₗ[ℂ] W) (T : HolRep G V) :
    repOp e T 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro w
  change repOp e T 1 w = w
  rw [repOp_apply, T.atOne, e.apply_symm_apply]

private theorem repOp_mul (e : V ≃ₗ[ℂ] W) (T : HolRep G V) (g k : G.carrier) :
    repOp e T (g * k) = repOp e T g * repOp e T k := by
  apply ContinuousLinearMap.ext
  intro w
  change repOp e T (g * k) w = repOp e T g (repOp e T k w)
  simp only [repOp_apply, e.symm_apply_apply, T.atMul]

private def repUnits (e : V ≃ₗ[ℂ] W) (T : HolRep G V) :
    G.carrier →* (W →L[ℂ] W)ˣ where
  toFun g :=
    { val := repOp e T g
      inv := repOp e T g⁻¹
      val_inv := by rw [← repOp_mul, mul_inv_cancel, repOp_one]
      inv_val := by rw [← repOp_mul, inv_mul_cancel, repOp_one] }
  map_one' := by
    apply Units.ext
    exact repOp_one e T
  map_mul' := by
    intro g k
    apply Units.ext
    exact repOp_mul e T g k

private theorem repOp_smooth (e : V ≃ₗ[ℂ] W) (T : HolRep G V) (g : G.carrier) :
    ContDiffAt ℂ ∞ (fun z => repOp e T (back G g z)) (center G g) := by
  let _ : FiniteDimensional ℂ (W →L[ℂ] W) := finiteOperators W
  apply smoothOfCoordinates
  intro l
  refine testSmooth (fun z => repOp e T (back G g z)) (center G g) ?_ l
  intro A B agree
  apply ContinuousLinearMap.ext
  intro w
  apply dualEq
  intro m
  let ev : (W →L[ℂ] W) →ₗ[ℂ] W :=
    { toFun := fun L => L w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact agree (m.comp ev) (T.hol g (e.symm w) (m.comp e.toLinearMap))

private theorem repUnits_hol [CompleteSpace W] (N : Subgroup G.carrier)
    (e : V ≃ₗ[ℂ] W) (T : HolRep G V) :
    HolomorphicHom G N (unitAtlas (W →L[ℂ] W)) ((repUnits e T).comp N.subtype) := by
  refine ⟨fun g => repUnits e T g, fun _ => rfl, ?_⟩
  intro n
  exact ⟨Eventually.of_forall (fun _ => Set.mem_univ _), repOp_smooth e T n.val⟩

private theorem restrictionInCoordinates [CompleteSpace W]
    (hj : IsComplexification G N j) (e : V ≃ₗ[ℂ] W)
    (R T : HolRep G V)
    (agree : ∀ k : K, ∀ v, R.act (j k).val v = T.act (j k).val v)
    (n : N) (v : V) : R.act n.val v = T.act n.val v := by
  let _ : FiniteDimensional ℂ (W →L[ℂ] W) := finiteOperators W
  have bij := hj.2 (W →L[ℂ] W) (W →L[ℂ] W)ˣ (unitAtlas (W →L[ℂ] W))
  have hres : ((repUnits e R).comp N.subtype).comp j =
      ((repUnits e T).comp N.subtype).comp j := by
    apply MonoidHom.ext
    intro k
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro w
    change e (R.act (j k).val (e.symm w)) = e (T.act (j k).val (e.symm w))
    rw [agree]
  have heq : (repUnits e R).comp N.subtype = (repUnits e T).comp N.subtype := by
    exact bij.2.1 (repUnits_hol N e R) (repUnits_hol N e T) hres
  have h := DFunLike.congr_fun heq n
  have hv := congrArg (fun a : (W →L[ℂ] W)ˣ => a.val (e v)) h
  change e (R.act n.val (e.symm (e v))) = e (T.act n.val (e.symm (e v))) at hv
  rw [e.symm_apply_apply] at hv
  exact e.injective hv

private theorem restrictionUnique [FiniteDimensional ℂ V]
    (hj : IsComplexification G N j) (R T : HolRep G V)
    (agree : ∀ k : K, ∀ v, R.act (j k).val v = T.act (j k).val v)
    (n : N) (v : V) : R.act n.val v = T.act n.val v := by
  let ι := ULift.{u} (Fin (Module.finrank ℂ V))
  let liftIndex : Fin (Module.finrank ℂ V) ≃ ι :=
    { toFun := fun i => ULift.up i
      invFun := fun i => i.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : Module.Basis ι ℂ V := (Module.finBasis ℂ V).reindex liftIndex
  exact restrictionInCoordinates hj b.equivFun R T agree n v

private def productRep (R : HolRep G U) (T : HolRep G V) : HolRep G (U × V) where
  act g :=
    { toFun := fun x => (R.act g x.1, T.act g x.2)
      map_add' := by
        intro x y
        exact Prod.ext (map_add (R.act g) x.1 y.1) (map_add (T.act g) x.2 y.2)
      map_smul' := by
        intro r x
        exact Prod.ext (map_smul (R.act g) r x.1) (map_smul (T.act g) r x.2) }
  atOne := fun x => Prod.ext (R.atOne x.1) (T.atOne x.2)
  atMul := fun g k x => Prod.ext (R.atMul g k x.1) (T.atMul g k x.2)
  hol := by
    intro g x l
    let a : U →ₗ[ℂ] ℂ := l.comp (LinearMap.inl ℂ U V)
    let b : V →ₗ[ℂ] ℂ := l.comp (LinearMap.inr ℂ U V)
    have e (u : U) (v : V) : l (u, v) = a u + b v := by
      change l (u, v) = l (u, 0) + l (0, v)
      rw [← map_add]
      have he : ((u, 0) : U × V) + (0, v) = (u, v) :=
        Prod.ext (add_zero u) (zero_add v)
      rw [he]
    change ScalarAt G g (fun k => l (R.act k x.1, T.act k x.2))
    have da := R.hol g x.1 a
    have db := T.hol g x.2 b
    unfold ScalarAt at da db ⊢
    simp only [e]
    exact da.add db

private def conjugateRep (T : HolRep G V) (a : V ≃ₗ[ℂ] V) : HolRep G V where
  act g := a.toLinearMap.comp ((T.act g).comp a.symm.toLinearMap)
  atOne := by
    intro v
    change a (T.act 1 (a.symm v)) = v
    rw [T.atOne, a.apply_symm_apply]
  atMul := by
    intro g k v
    change a (T.act (g * k) (a.symm v)) =
      a (T.act g (a.symm (a (T.act k (a.symm v)))))
    rw [a.symm_apply_apply, T.atMul]
  hol := fun g v l => T.hol g (a.symm v) (l.comp a.toLinearMap)

private theorem extendCommutation [FiniteDimensional ℂ V]
    (hj : IsComplexification G N j) (T : HolRep G V) (a : V ≃ₗ[ℂ] V)
    (hk : ∀ k : K, ∀ v, a (T.act (j k).val v) = T.act (j k).val (a v))
    (n : N) (v : V) : a (T.act n.val v) = T.act n.val (a v) := by
  have agree (k : K) (x : V) :
      (conjugateRep T a).act (j k).val x = T.act (j k).val x := by
    change a (T.act (j k).val (a.symm x)) = _
    rw [hk, a.apply_symm_apply]
  have h := restrictionUnique hj (conjugateRep T a) T agree n (a v)
  change a (T.act n.val (a.symm (a v))) = T.act n.val (a v) at h
  rw [a.symm_apply_apply] at h
  exact h

private def shear (q : V →ₗ[ℂ] U) : (U × V) ≃ₗ[ℂ] (U × V) where
  toFun x := (x.1 + q x.2, x.2)
  invFun x := (x.1 - q x.2, x.2)
  left_inv := by
    intro x
    change (x.1 + q x.2 - q x.2, x.2) = x
    simp
  right_inv := by
    intro x
    change (x.1 - q x.2 + q x.2, x.2) = x
    simp
  map_add' := by
    intro x y
    apply Prod.ext
    · change x.1 + y.1 + q (x.2 + y.2) = x.1 + q x.2 + (y.1 + q y.2)
      rw [map_add]
      abel
    · rfl
  map_smul' := by
    intro r x
    apply Prod.ext
    · change r • x.1 + q (r • x.2) = r • (x.1 + q x.2)
      rw [map_smul, smul_add]
    · rfl

/-- The shear commutes with the direct sum precisely when q intertwines.
This applies the universal property to a possibly noninvertible q. -/
private theorem extendIntertwining [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (hj : IsComplexification G N j) (R : HolRep G U) (T : HolRep G V)
    (q : V →ₗ[ℂ] U)
    (hk : ∀ k : K, ∀ v, q (T.act (j k).val v) = R.act (j k).val (q v))
    (n : N) (v : V) : q (T.act n.val v) = R.act n.val (q v) := by
  have hs (k : K) (x : U × V) :
      shear q ((productRep R T).act (j k).val x) =
        (productRep R T).act (j k).val (shear q x) := by
    apply Prod.ext
    · change R.act (j k).val x.1 + q (T.act (j k).val x.2) =
        R.act (j k).val (x.1 + q x.2)
      rw [map_add, hk]
    · rfl
  have e := extendCommutation hj (productRep R T) (shear q) hs n (0, v)
  have a := congrArg (fun x : U × V => x.1) e
  change R.act n.val 0 + q (T.act n.val v) = R.act n.val (0 + q v) at a
  simpa only [map_zero, zero_add] using a

end UniversalProperty

section Integration

open MeasureTheory

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

private theorem intContinuous (μ : Measure K) [IsFiniteMeasure μ]
    {f : K → ℂ} (hf : Continuous f) : Integrable f μ := by
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private theorem intSum (μ : Measure K) [IsFiniteMeasure μ] {ι : Type v}
    (s : Finset ι) (f : ι → K → ℂ) (hf : ∀ i, Continuous (f i)) :
    (∫ k, (∑ i ∈ s, f i k) ∂μ) = ∑ i ∈ s, ∫ k, f i k ∂μ := by
  suffices h : Continuous (fun k => ∑ i ∈ s, f i k) ∧
      (∫ k, (∑ i ∈ s, f i k) ∂μ) = ∑ i ∈ s, ∫ k, f i k ∂μ from h.2
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp only [Finset.sum_empty]
      exact continuous_const
    · simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [integral_add (intContinuous μ (hf i)) (intContinuous μ ih.1), ih.2]

variable {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private theorem integrateLinear [FiniteDimensional ℂ U]
    (μ : Measure K) [IsFiniteMeasure μ] (F : K → V →ₗ[ℂ] U)
    (hc : ∀ v (l : U →ₗ[ℂ] ℂ), Continuous (fun k => l (F k v))) :
    ∃ A : V →ₗ[ℂ] U, ∀ v (l : U →ₗ[ℂ] ℂ), l (A v) = ∫ k, l (F k v) ∂μ := by
  let b := Module.finBasis ℂ U
  let a (v : V) : U := ∑ i, (∫ k, b.coord i (F k v) ∂μ) • b i
  have ha (v : V) (l : U →ₗ[ℂ] ℂ) : l (a v) = ∫ k, l (F k v) ∂μ := by
    let f (i : Fin (Module.finrank ℂ U)) (k : K) := b.coord i (F k v) * l (b i)
    have hf (i : Fin (Module.finrank ℂ U)) : Continuous (f i) :=
      (hc v (b.coord i)).mul continuous_const
    have e : (fun k => l (F k v)) = fun k => ∑ i, f i k :=
      funext fun k => expandScalar b l (F k v)
    unfold a
    rw [e, map_sum, intSum μ Finset.univ f hf]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [f]
    rw [map_smul, smul_eq_mul, integral_mul_const]
  have hadd (v w : V) : a (v + w) = a v + a w := by
    apply dualEq
    intro l
    rw [ha, map_add l, ha, ha]
    simp only [map_add]
    exact integral_add (intContinuous μ (hc v l)) (intContinuous μ (hc w l))
  have hsmul (r : ℂ) (v : V) : a (r • v) = r • a v := by
    apply dualEq
    intro l
    rw [ha, map_smul l, ha]
    simp only [map_smul, smul_eq_mul, integral_const_mul]
  exact ⟨{ toFun := a, map_add' := hadd, map_smul' := hsmul }, ha⟩

end Integration

section Averaging

open MeasureTheory

variable {G : ComplexManifold.{u}} [Group G.carrier]
variable {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private theorem compactRetract [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (R : HolRep G U) (T : HolRep G V)
    {K : Type u} [Group K] [TopologicalSpace K]
    [T2Space K] [CompactSpace K] [IsTopologicalGroup K]
    (j : K →* G.carrier) (hj : Continuous j)
    (i : U →ₗ[ℂ] V) (hi : Intertwines R T i) (p : V →ₗ[ℂ] U)
    (hp : ∀ u, p (i u) = u) :
    ∃ q : V →ₗ[ℂ] U, (∀ u, q (i u) = u) ∧
      ∀ a : K, ∀ v, q (T.act (j a) v) = R.act (j a) (q v) := by
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let F : K → V →ₗ[ℂ] U := fun k => translate R T (j k) p
  have hc (v : V) (l : U →ₗ[ℂ] ℂ) : Continuous (fun k => l (F k v)) := by
    let a : K → V := fun k => T.act (j k)⁻¹ v
    let L : K → V →ₗ[ℂ] ℂ := fun k => (l.comp (R.act (j k))).comp p
    have hL (w : V) : Continuous (fun k => L k w) := by
      have hw := (coeffContinuous R (p w) l).comp hj
      exact hw
    have ha (m : V →ₗ[ℂ] ℂ) : Continuous (fun k => m (a k)) := by
      have hInv : Continuous (fun k : K => (j k)⁻¹) := by
        have d : Continuous (fun k : K => j (k⁻¹)) := hj.comp continuous_inv
        simpa only [map_inv] using d
      have hm := (coeffContinuous T v m).comp hInv
      exact hm
    exact continuousPairing L a hL ha
  obtain ⟨A, hA⟩ := integrateLinear μ F hc
  let m : ℂ := ∫ _ : K, (1 : ℂ) ∂μ
  have hm : m ≠ 0 := by
    have hμ : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos μ Set.univ_nonempty))
        (measure_ne_top μ Set.univ)
    dsimp only [m]
    rw [integral_const]
    exact smul_ne_zero hμ.ne' one_ne_zero
  have hconst (z : ℂ) : (∫ _ : K, z ∂μ) = m * z := by
    dsimp only [m]
    rw [← integral_mul_const]
    simp only [one_mul]
  have hFi (k : K) (u : U) : F k (i u) = u :=
    translateLeft R T i hi p hp (j k) u
  refine ⟨m⁻¹ • A, ?_, ?_⟩
  · intro u
    apply dualEq
    intro l
    change l (m⁻¹ • A (i u)) = l u
    rw [map_smul, smul_eq_mul, hA]
    simp only [hFi]
    rw [hconst, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  · intro a v
    apply dualEq
    intro l
    change l (m⁻¹ • A (T.act (j a) v)) = l (R.act (j a) (m⁻¹ • A v))
    simp only [map_smul]
    apply congrArg (fun z : ℂ => m⁻¹ • z)
    change l (A (T.act (j a) v)) = (l.comp (R.act (j a))) (A v)
    rw [hA, hA]
    let ψ (k : K) := l (F k (T.act (j a) v))
    have hleft : (∫ k : K, ψ (a * k) ∂μ) = ∫ k : K, ψ k ∂μ := by
      apply integral_mul_left_eq_self
    change (∫ k : K, ψ k ∂μ) = ∫ k : K, l (R.act (j a) (F k v)) ∂μ
    rw [← hleft]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro k
    change l (translate R T (j (a * k)) p (T.act (j a) v)) =
      l (R.act (j a) (translate R T (j k) p v))
    rw [map_mul, translateMul, translateEval]

/-- A retraction fixed by a subgroup of finite index has a finite orbit.
The normalized sum over that orbit is an invariant retraction. -/
private theorem finiteRetract (R : HolRep G U) (T : HolRep G V)
    (N : Subgroup G.carrier) (D : Finset G.carrier)
    (hD : ∀ g : G.carrier, ∃ d ∈ D, ∃ n ∈ N, g = d * n)
    (i : U →ₗ[ℂ] V) (hi : Intertwines R T i) (p : V →ₗ[ℂ] U)
    (hp : ∀ u, p (i u) = u)
    (hN : ∀ n ∈ N, ∀ v, p (T.act n v) = R.act n (p v)) :
    ∃ q : V →ₗ[ℂ] U, (∀ u, q (i u) = u) ∧ Intertwines T R q := by
  have hfix (n : G.carrier) (hn : n ∈ N) : translate R T n p = p := by
    apply LinearMap.ext
    intro v
    change R.act n (p (T.act n⁻¹ v)) = p v
    rw [← hN n hn, ← T.atMul, mul_inv_cancel, T.atOne]
  let O : Set (V →ₗ[ℂ] U) := Set.range (fun g => translate R T g p)
  have hfin : O.Finite := by
    refine (D.finite_toSet.image (fun g => translate R T g p)).subset ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨d, hd, n, hn, rfl⟩ := hD g
    refine ⟨d, hd, ?_⟩
    change translate R T d p = translate R T (d * n) p
    rw [translateMul, hfix n hn]
  let _ : Fintype O := hfin.fintype
  let _ : Nonempty O := ⟨⟨translate R T 1 p, 1, rfl⟩⟩
  let turn (g : G.carrier) (f : O) : O :=
    ⟨translate R T g f.val, by
      obtain ⟨k, hk⟩ := f.property
      change translate R T k p = f.val at hk
      refine ⟨g * k, ?_⟩
      change translate R T (g * k) p = translate R T g f.val
      rw [translateMul, hk]⟩
  have undo (a b : G.carrier) (hab : a * b = 1) (f : O) : turn a (turn b f) = f := by
    apply Subtype.ext
    change translate R T a (translate R T b f.val) = f.val
    rw [← translateMul, hab, translateOne]
  let perm (g : G.carrier) : O ≃ O :=
    ⟨turn g, turn g⁻¹, undo _ _ (inv_mul_cancel g), undo _ _ (mul_inv_cancel g)⟩
  have hnum : (Fintype.card O : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heval (f : O) (u : U) : f.val (i u) = u := by
    obtain ⟨g, hg⟩ := f.property
    rw [← hg]
    exact translateLeft R T i hi p hp g u
  have he (u : U) : (∑ f : O, f.val (i u)) = (Fintype.card O : ℂ) • u := by
    simp only [heval, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  refine ⟨(Fintype.card O : ℂ)⁻¹ • (∑ f : O, f.val), ?_, ?_⟩
  · intro u
    rw [LinearMap.smul_apply, LinearMap.sum_apply, he, smul_smul,
      inv_mul_cancel₀ hnum, one_smul]
  · intro g v
    have e := Equiv.sum_comp (perm g) (fun f : O => f.val (T.act g v))
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rw [← e]
    apply congrArg (fun u : U => (Fintype.card O : ℂ)⁻¹ • u)
    refine Finset.sum_congr rfl ?_
    intro f _
    exact translateEval R T g f.val v

/-- Complete reducibility in retraction form, proved by compact averaging,
extension to the identity component and finite orbit averaging. -/
private theorem invariantRetract [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (red : Reductive G) (R : HolRep G U) (T : HolRep G V) (i : U →ₗ[ℂ] V)
    (hi : Intertwines R T i) (p : V →ₗ[ℂ] U) (hp : ∀ u, p (i u) = u) :
    ∃ q : V →ₗ[ℂ] U, (∀ u, q (i u) = u) ∧ Intertwines T R q := by
  obtain ⟨N, _, ⟨D, hD⟩, ⟨C⟩⟩ := red
  let _ : Group C.K := C.grp
  let _ : TopologicalSpace C.K := C.topology
  let _ : T2Space C.K := C.hausdorff
  let _ : CompactSpace C.K := C.compact
  let _ : IsTopologicalGroup C.K := C.topGroup
  have hj : Continuous (N.subtype.comp C.j) := by
    have hc := continuous_subtype_val.comp C.universal.1
    exact hc
  obtain ⟨q, hq, hqK⟩ := compactRetract R T (N.subtype.comp C.j) hj i hi p hp
  apply finiteRetract R T N D hD i hi q hq
  intro n hn v
  exact extendIntertwining C.universal R T q hqK (⟨n, hn⟩ : N) v

end Averaging

section EffectiveRepresentation

variable {G Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]

private def preliminary (h : HolAction G Y) : H0 Y →ₗ[ℂ] Effective h :=
  Classical.choose (linearRetract (tauHat0 h) (tauHat0_injective h))

private theorem preliminaryLeft (h : HolAction G Y) (u : Effective h) :
    preliminary h (tauHat0 h u) = u :=
  Classical.choose_spec (linearRetract (tauHat0 h) (tauHat0_injective h)) u

def effectiveAction (h : HolAction G Y) (g : G.carrier) : Effective h →ₗ[ℂ] Effective h :=
  (preliminary h).comp ((moveFields h g).comp (tauHat0 h))

private theorem compatible (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) (u : Effective h) :
    tauHat0 h (effectiveAction h g u) = moveFields h g (tauHat0 h u) := by
  have hm : tauHat0 h u ∈ LinearMap.range (tau0 h) :=
    ((tau0 h).quotKerEquivRange u).property
  obtain ⟨ξ, hξ⟩ := hm
  change tauHat0 h (preliminary h (moveFields h g (tauHat0 h u))) = _
  rw [← hξ, moveTau hg h g ξ, ← tauHat0_quotient h (adjoint G g ξ), preliminaryLeft]

/-- The action on the effective Lie algebra is the quotient of Ad. -/
theorem effectiveAction_quotient (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) (ξ : G.model) :
    effectiveAction h g (quotientMap h ξ) = quotientMap h (adjoint G g ξ) := by
  apply tauHat0_injective h
  rw [compatible hg h, tauHat0_quotient, tauHat0_quotient, moveTau hg h]

/-- The imported effective quotient is the quotient by ker τ₀. Its map
is the negative differential of the orbit map, as in `eq:tau0`. -/
theorem quotientOrbitFormula (h : HolAction G Y) (ξ : G.model) (y : Y.carrier) :
    (tauHat0 h ((LinearMap.ker (tau0 h)).mkQ ξ)).val y =
      -(jac G Y 1 y (fun g => g • y) ξ) := by
  change (tauHat0 h (quotientMap h ξ)).val y = _
  exact (congrArg (fun v : H0 Y => v.val y) (tauHat0_quotient h ξ)).trans (by rfl)

/-- The initial velocity of exp(-tξ) is -ξ. Complex linearity moves the
minus sign inside the derivative of the orbit map. -/
theorem quotientVelocity (h : HolAction G Y) (ξ : G.model) (y : Y.carrier) :
    (tauHat0 h (quotientMap h ξ)).val y = jac G Y 1 y (fun g => g • y) (-ξ) :=
  (quotientOrbitFormula h ξ y).trans (map_neg (jac G Y 1 y (fun g => g • y)) ξ).symm

def fieldRep (hg : ComplexGroup G) (h : HolAction G Y) [FiniteDimensional ℂ (H0 Y)] :
    HolRep G (H0 Y) where
  act := moveFields h
  atOne := moveOne h
  atMul := moveMul h
  hol := moveHol hg h

def effectiveRep (hg : ComplexGroup G) (h : HolAction G Y) [FiniteDimensional ℂ (H0 Y)] :
    HolRep G (Effective h) where
  act := effectiveAction h
  atOne := by
    intro u
    apply tauHat0_injective h
    rw [compatible hg h, moveOne]
  atMul := by
    intro g k u
    apply tauHat0_injective h
    simp only [compatible hg h, moveMul]
  hol := fun g u l => moveHol hg h g (tauHat0 h u) (l.comp (preliminary h))

theorem tauIntertwines (hg : ComplexGroup G) (h : HolAction G Y)
    [FiniteDimensional ℂ (H0 Y)] :
    Intertwines (effectiveRep hg h) (fieldRep hg h) (tauHat0 h) := compatible hg h

/-- The invariant complement W is the kernel of r. Every field decomposes
uniquely as τ̂₀(u) plus a member of W. -/
theorem tauComplement (hg : ComplexGroup G) (h : HolAction G Y)
    (red : Reductive G) [FiniteDimensional ℂ (H0 Y)] :
    ∃ r : H0 Y →ₗ[ℂ] Effective h,
      (∀ u, r (tauHat0 h u) = u) ∧
      Intertwines (fieldRep hg h) (effectiveRep hg h) r ∧
      (∀ (g : G.carrier) (v : H0 Y), v ∈ LinearMap.ker r →
        (fieldRep hg h).act g v ∈ LinearMap.ker r) ∧
      ∀ v : H0 Y, ∃! u : Effective h, v - tauHat0 h u ∈ LinearMap.ker r := by
  let _ : FiniteDimensional ℂ (Effective h) :=
    FiniteDimensional.of_injective (tauHat0 h) (tauHat0_injective h)
  obtain ⟨r, hr, hrG⟩ := invariantRetract red (effectiveRep hg h) (fieldRep hg h)
    (tauHat0 h) (tauIntertwines hg h) (preliminary h) (preliminaryLeft h)
  refine ⟨r, hr, hrG, ?_, ?_⟩
  · intro g v hv
    change r v = 0 at hv
    change r ((fieldRep hg h).act g v) = 0
    rw [hrG g v, hv, map_zero]
  · intro v
    refine ⟨r v, ?_, ?_⟩
    · change r (v - tauHat0 h (r v)) = 0
      rw [map_sub, hr, sub_self]
    · intro u hu
      change r (v - tauHat0 h u) = 0 at hu
      rw [map_sub, hr] at hu
      exact (sub_eq_zero.mp hu).symm

/-- Joint holomorphy of the vertical vector field in a product chart. -/
def ProductFieldAt (S Y : ComplexManifold.{u}) (s : S.carrier)
    (F : S.carrier → H0 Y) : Prop :=
  ∀ c : Y.carrier, ContDiffAt ℂ ∞
    (fun z : S.model × Y.model => fieldCoordinate Y c z.2 (F (back S s z.1)))
    (center S s, center Y c)

/-- In a principal trivialization both the quotient action map and the
projection along W preserve the analytic sections of the respective
bundles. The field condition is joint holomorphy in base and fiber. -/
theorem productSplitting (S : ComplexManifold.{u}) (hg : ComplexGroup G)
    (h : HolAction G Y) (red : Reductive G) [FiniteDimensional ℂ (H0 Y)] :
    ∃ r : H0 Y →ₗ[ℂ] Effective h,
      (∀ u, r (tauHat0 h u) = u) ∧
      Intertwines (fieldRep hg h) (effectiveRep hg h) r ∧
      (∀ (s : S.carrier) (a : S.carrier → Effective h),
        (∀ l : Effective h →ₗ[ℂ] ℂ, ScalarAt S s (fun t => l (a t))) →
        ProductFieldAt S Y s (fun t => tauHat0 h (a t))) ∧
      ∀ (s : S.carrier) (F : S.carrier → H0 Y), ProductFieldAt S Y s F →
        ∀ l : Effective h →ₗ[ℂ] ℂ, ScalarAt S s (fun t => l (r (F t))) := by
  obtain ⟨r, hr, hrG, _⟩ := tauComplement hg h red
  refine ⟨r, hr, hrG, ?_, ?_⟩
  · intro s a ha
    exact (joint_iff (S := S) (Y := Y) s (fun t => tauHat0 h (a t))).mp
      (fun l => ha (l.comp (tauHat0 h)))
  · intro s F hF l
    exact (joint_iff (S := S) (Y := Y) s F).mpr hF (l.comp r)

end EffectiveRepresentation

/-- A holomorphic principal bundle with an open trivialization around
each base point. The mutually inverse coordinate maps are
p ↦ (proj p, label i p) and (s,g) ↦ right (lift i s) g. -/
structure Principal (S G P : ComplexManifold.{u}) [Group G.carrier] where
  proj : P.carrier → S.carrier
  right : P.carrier → G.carrier → P.carrier
  right_one : ∀ p, right p 1 = p
  right_mul : ∀ p g k, right (right p g) k = right p (g * k)
  proj_right : ∀ p g, proj (right p g) = proj p
  proj_hol : ∀ p, Regular P S p (proj p) proj
  right_hol : HolTwo P G P right
  domain : S.carrier → Set S.carrier
  domain_open : ∀ i, IsOpen (domain i)
  cover : ∀ s, s ∈ domain s
  lift : S.carrier → S.carrier → P.carrier
  label : S.carrier → P.carrier → G.carrier
  lift_proj : ∀ i s, s ∈ domain i → proj (lift i s) = s
  lift_hol : ∀ i s, s ∈ domain i → Regular S P s (lift i s) (lift i)
  label_hol : ∀ i p, proj p ∈ domain i → Regular P G p (label i p) (label i)
  label_right : ∀ i s, s ∈ domain i → ∀ g, label i (right (lift i s) g) = g
  right_label : ∀ i p, proj p ∈ domain i → right (lift i (proj p)) (label i p) = p

section Bundles

variable {S G P : ComplexManifold.{u}} [Group G.carrier] (B : Principal S G P)
variable {U V : Type u} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

abbrev PrincipalFiber (s : S.carrier) := {p : P.carrier // B.proj p = s}

def actAt {s : S.carrier} (p : PrincipalFiber B s) (g : G.carrier) : PrincipalFiber B s :=
  ⟨B.right p.val g, (B.proj_right p.val g).trans p.property⟩

def origin (i s : S.carrier) (hs : s ∈ B.domain i) : PrincipalFiber B s :=
  ⟨B.lift i s, B.lift_proj i s hs⟩

private theorem recover {i s : S.carrier} (hs : s ∈ B.domain i)
    (p : PrincipalFiber B s) : actAt B (origin B i s hs) (B.label i p.val) = p := by
  apply Subtype.ext
  have h := B.right_label i p.val (by rw [p.property]; exact hs)
  rw [p.property] at h
  exact h

private theorem labelAct {i s : S.carrier} (hs : s ∈ B.domain i)
    (p : PrincipalFiber B s) (g : G.carrier) :
    B.label i (actAt B p g).val = B.label i p.val * g := by
  have e : B.right (B.lift i s) (B.label i p.val) = p.val :=
    congrArg (fun q : PrincipalFiber B s => q.val) (recover B hs p)
  change B.label i (B.right p.val g) = _
  calc
    _ = B.label i (B.right (B.right (B.lift i s) (B.label i p.val)) g) := by rw [e]
    _ = _ := by rw [B.right_mul, B.label_right i s hs]

/-- The fiber of P ×_G U, realized by compatible coordinates in all
principal frames over s. -/
def Fiber (R : HolRep G U) (s : S.carrier) : Submodule ℂ (PrincipalFiber B s → U) where
  carrier := {f | ∀ p g, f p = R.act g (f (actAt B p g))}
  zero_mem' := by
    intro p g
    exact (map_zero (R.act g)).symm
  add_mem' := by
    intro f k hf hk p g
    change f p + k p = R.act g (f (actAt B p g) + k (actAt B p g))
    rw [map_add, ← hf p g, ← hk p g]
  smul_mem' := by
    intro r f hf p g
    change r • f p = R.act g (r • f (actAt B p g))
    rw [map_smul, ← hf p g]

def chart (R : HolRep G U) (i s : S.carrier) (hs : s ∈ B.domain i) :
    Fiber B R s →ₗ[ℂ] U where
  toFun x := x.val (origin B i s hs)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem chartBijective (R : HolRep G U) (i s : S.carrier) (hs : s ∈ B.domain i) :
    Function.Bijective (chart B R i s hs) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext p
    have hx := x.property (origin B i s hs) (B.label i p.val)
    have hy := y.property (origin B i s hs) (B.label i p.val)
    rw [recover B hs p] at hx hy
    have hxy' : x.val (origin B i s hs) = y.val (origin B i s hs) := hxy
    have e : R.act (B.label i p.val) (x.val p) = R.act (B.label i p.val) (y.val p) :=
      hx.symm.trans (hxy'.trans hy)
    have e' := congrArg (R.act ((B.label i p.val)⁻¹)) e
    simpa only [← R.atMul, inv_mul_cancel, R.atOne] using e'
  · intro u
    let f : PrincipalFiber B s → U := fun p => R.act ((B.label i p.val)⁻¹) u
    have hf : f ∈ Fiber B R s := by
      intro p g
      change R.act ((B.label i p.val)⁻¹) u =
        R.act g (R.act ((B.label i (actAt B p g).val)⁻¹) u)
      rw [labelAct B hs p g, mul_inv_rev, ← R.atMul, ← mul_assoc, mul_inv_cancel, one_mul]
    refine ⟨⟨f, hf⟩, ?_⟩
    have ht := B.label_right i s hs (1 : G.carrier)
    rw [B.right_one] at ht
    change R.act ((B.label i (B.lift i s))⁻¹) u = u
    rw [ht, inv_one, R.atOne]

/-- A holomorphic bundle morphism has holomorphic matrix coefficients
in every pair of local trivializations. -/
def HolMap (R : HolRep G U) (T : HolRep G V)
    (F : ∀ s, Fiber B R s →ₗ[ℂ] Fiber B T s) : Prop :=
  ∀ i j, ∃ M : S.carrier → U →ₗ[ℂ] V,
    (∀ s, s ∈ B.domain i → s ∈ B.domain j → ∀ u (l : V →ₗ[ℂ] ℂ),
      ScalarAt S s (fun t => l (M t u))) ∧
    ∀ s (hi : s ∈ B.domain i) (hj : s ∈ B.domain j) (x : Fiber B R s),
      chart B T j s hj (F s x) = M s (chart B R i s hi x)

/-- A finite-dimensional vector bundle atlas with holomorphic changes
of trivialization. The identity expressed in two frames supplies the
transition matrices. -/
def HolBundle (R : HolRep G U) : Prop :=
  FiniteDimensional ℂ U ∧
  (∀ i s (hs : s ∈ B.domain i), Function.Bijective (chart B R i s hs)) ∧
  HolMap B R R (fun _ => LinearMap.id)

def induced (R : HolRep G U) (T : HolRep G V) (i : U →ₗ[ℂ] V)
    (hi : Intertwines R T i) (s : S.carrier) : Fiber B R s →ₗ[ℂ] Fiber B T s where
  toFun x := ⟨fun p => i (x.val p), by
    intro p g
    exact (congrArg i (x.property p g)).trans (hi g (x.val (actAt B p g)))⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext p
    exact map_add i (x.val p) (y.val p)
  map_smul' := by
    intro r x
    apply Subtype.ext
    funext p
    exact map_smul i r (x.val p)

theorem inducedHol (R : HolRep G U) (T : HolRep G V)
    (i : U →ₗ[ℂ] V) (hi : Intertwines R T i) :
    HolMap B R T (induced B R T i hi) := by
  intro a b
  refine ⟨fun t => i.comp (R.act (B.label b (B.lift a t))), ?_, ?_⟩
  · intro s ha hb u l
    have m : B.proj (B.lift a s) ∈ B.domain b := by
      rw [B.lift_proj a s ha]
      exact hb
    have z1 := paramMap (B := P) (f := B.lift a) (paramBack S s) (B.lift_hol a s ha)
    have z := paramMap (B := G) (f := B.label b) z1 (B.label_hol b (B.lift a s) m)
    have hd := R.hol (B.label b (B.lift a s)) u (l.comp i)
    have d : ContDiffAt ℂ ∞
        (fun w => (l.comp i) (R.act (back G (B.label b (B.lift a s)) w) u))
        (frame G (B.label b (B.lift a s))
          (B.label b (B.lift a (back S s (center S s))))) := by
      rw [back_center]
      exact hd
    unfold ScalarAt
    have dc := d.comp (center S s) z.2.2
    apply dc.congr_of_eventuallyEq
    filter_upwards [z.2.1] with w hw
    have e : back G (B.label b (B.lift a s))
        (frame G (B.label b (B.lift a s)) (B.label b (B.lift a (back S s w)))) =
        B.label b (B.lift a (back S s w)) :=
      (frame G (B.label b (B.lift a s))).left_inv hw
    simp only [Function.comp_apply, LinearMap.comp_apply, e]
  · intro s ha hb x
    have e := x.property (origin B b s hb) (B.label b (origin B a s ha).val)
    rw [recover B hb (origin B a s ha)] at e
    exact congrArg i e

theorem associatedHol (R : HolRep G U) [FiniteDimensional ℂ U] : HolBundle B R := by
  refine ⟨inferInstance, chartBijective B R, ?_⟩
  have h : Intertwines R R (LinearMap.id : U →ₗ[ℂ] U) := fun _ _ => rfl
  have e : induced B R R LinearMap.id h =
      (fun s => (LinearMap.id : Fiber B R s →ₗ[ℂ] Fiber B R s)) := by
    funext s
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext p
    rfl
  have H := inducedHol B R R LinearMap.id h
  rw [e] at H
  exact H

/-- Both bundles have holomorphic atlases, the morphism is holomorphic
and fiberwise injective, and one global holomorphic morphism is its
left inverse on every fiber. -/
def SplitInjective (R : HolRep G U) (T : HolRep G V)
    (F : ∀ s, Fiber B R s →ₗ[ℂ] Fiber B T s) : Prop :=
  HolBundle B R ∧ HolBundle B T ∧ HolMap B R T F ∧
  (∀ s, Function.Injective (F s)) ∧
  ∃ L : (∀ s, Fiber B T s →ₗ[ℂ] Fiber B R s),
    HolMap B T R L ∧ ∀ s, (L s).comp (F s) = LinearMap.id

end Bundles

section Application

variable {S G P Y : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]

/-- Vertical fields in different principal frames agree exactly when
they transform by the differential of the action. With verticalSlice
and joint_iff this identifies the target atlas with the holomorphic
direct image of the relative tangent bundle. -/
theorem field_fiber_iff (B : Principal S G P) (hg : ComplexGroup G)
    (h : HolAction G Y) [FiniteDimensional ℂ (H0 Y)] {s : S.carrier}
    (v : PrincipalFiber B s → H0 Y) :
    v ∈ Fiber B (fieldRep hg h) s ↔
      ∀ (p : PrincipalFiber B s) (g : G.carrier) (y : Y.carrier),
        (v p).val (g • y) = leftDerivative G Y g y ((v (actAt B p g)).val y) := by
  constructor
  · intro hv p g y
    have e : v p = moveFields h g (v (actAt B p g)) := hv p g
    exact (congrArg (fun w : H0 Y => w.val (g • y)) e).trans
      (moveEval h g (v (actAt B p g)) y)
  · intro hv p g
    change v p = moveFields h g (v (actAt B p g))
    apply Subtype.ext
    funext z
    obtain ⟨y, rfl⟩ : ∃ y : Y.carrier, g • y = z :=
      ⟨g⁻¹ • z, smul_inv_smul _ _⟩
    exact (hv p g y).trans (moveEval h g (v (actAt B p g)) y).symm

/-- The morphism `eq:morphism_tau_hat` in the associated-bundle
coordinates of Lemma 2.28. Its source is the effective adjoint bundle. -/
def holTauHat (B : Principal S G P) (hg : ComplexGroup G) (h : HolAction G Y)
    [FiniteDimensional ℂ (H0 Y)] :
    ∀ s, Fiber B (effectiveRep hg h) s →ₗ[ℂ] Fiber B (fieldRep hg h) s :=
  induced B (effectiveRep hg h) (fieldRep hg h) (tauHat0 h) (tauIntertwines hg h)

theorem holTauHat_frame (B : Principal S G P) (hg : ComplexGroup G)
    (h : HolAction G Y) [FiniteDimensional ℂ (H0 Y)]
    (i s : S.carrier) (hs : s ∈ B.domain i)
    (x : Fiber B (effectiveRep hg h) s) :
    chart B (fieldRep hg h) i s hs (holTauHat B hg h s x) =
      tauHat0 h (chart B (effectiveRep hg h) i s hs x) := rfl

/-- This is the fiberwise descent equation corresponding to
smooth_descent_iff. In every principal frame the original map τ₀ on
representatives determines the effective morphism. -/
theorem holTauHat_descent_iff (B : Principal S G P) (hg : ComplexGroup G)
    (h : HolAction G Y) [FiniteDimensional ℂ (H0 Y)] {s : S.carrier}
    (x : Fiber B (effectiveRep hg h) s) (p : PrincipalFiber B s) (ξ : G.model) :
    (holTauHat B hg h s x).val p = tau0 h ξ ↔ x.val p = quotientMap h ξ := by
  change tauHat0 h (x.val p) = tau0 h ξ ↔ _
  exact ⟨fun e => tauHat0_injective h (e.trans (tauHat0_quotient h ξ).symm),
    fun e => (congrArg (tauHat0 h) e).trans (tauHat0_quotient h ξ)⟩

/-- On quotient representatives the morphism is the negative complex
differential of the orbit map at the identity. -/
theorem holTauHat_quotient (B : Principal S G P) (hg : ComplexGroup G)
    (h : HolAction G Y) [FiniteDimensional ℂ (H0 Y)] {s : S.carrier}
    (x : Fiber B (effectiveRep hg h) s) (p : PrincipalFiber B s)
    (ξ : G.model) (hx : x.val p = (LinearMap.ker (tau0 h)).mkQ ξ)
    (y : Y.carrier) :
    ((holTauHat B hg h s x).val p).val y = -(jac G Y 1 y (fun g => g • y) ξ) := by
  change (tauHat0 h (x.val p)).val y = _
  exact (congrArg (fun u => (tauHat0 h u).val y) hx).trans (quotientOrbitFormula h ξ y)

/-- The formula in `eq:tau0` determines the entire bundle morphism
uniquely. Every effective coordinate has a Lie algebra representative,
so the condition tests all fibers and all their vectors. -/
theorem holTauHat_characterization (B : Principal S G P) (hg : ComplexGroup G)
    (h : HolAction G Y) [FiniteDimensional ℂ (H0 Y)]
    (F : ∀ s, Fiber B (effectiveRep hg h) s →ₗ[ℂ] Fiber B (fieldRep hg h) s) :
    F = holTauHat B hg h ↔
      ∀ (s : S.carrier) (x : Fiber B (effectiveRep hg h) s)
        (p : PrincipalFiber B s) (ξ : G.model), x.val p = quotientMap h ξ →
        ∀ y : Y.carrier, ((F s x).val p).val y = jac G Y 1 y (fun g => g • y) (-ξ) := by
  have heval (s : S.carrier) (x : Fiber B (effectiveRep hg h) s)
      (p : PrincipalFiber B s) (ξ : G.model) (hx : x.val p = quotientMap h ξ)
      (y : Y.carrier) :
      ((holTauHat B hg h s x).val p).val y = jac G Y 1 y (fun g => g • y) (-ξ) := by
    change (tauHat0 h (x.val p)).val y = _
    exact (congrArg (fun u => (tauHat0 h u).val y) hx).trans (quotientVelocity h ξ y)
  constructor
  · intro e
    rw [e]
    exact heval
  · intro hF
    funext s
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext p
    have hm : tauHat0 h (x.val p) ∈ LinearMap.range (tau0 h) :=
      ((tau0 h).quotKerEquivRange (x.val p)).property
    obtain ⟨ξ, hξ⟩ := hm
    have hx : x.val p = quotientMap h ξ :=
      tauHat0_injective h (hξ.symm.trans (tauHat0_quotient h ξ).symm)
    apply Subtype.ext
    funext y
    exact (hF s x p ξ hx y).trans (heval s x p ξ hx y).symm

/-- Lemma 2.35. Holomorphic multiplication, inversion and action are
spelled out to make the scope of the group hypothesis explicit.
The invariant projection along W descends to a holomorphic left inverse
of the natural effective infinitesimal action. The proof includes groups
with finitely many connected components. -/
theorem lemma235 (B : Principal S G P)
    (hmul : HolTwo G G G (fun a b => a * b))
    (hinv : ∀ a c : G.carrier, a⁻¹ ∈ (frame G c).source →
      Regular G G a c (fun b => b⁻¹))
    (hact : HolTwo G Y Y (fun g y => g • y))
    (red : Reductive G) [FiniteDimensional ℂ (H0 Y)] :
    let hg : ComplexGroup G := (group_chart_criterion G).mpr ⟨hmul, hinv⟩
    let h : HolAction G Y := (action_chart_criterion G Y).mpr hact
    SplitInjective B (effectiveRep hg h) (fieldRep hg h) (holTauHat B hg h) := by
  let hg : ComplexGroup G := (group_chart_criterion G).mpr ⟨hmul, hinv⟩
  let h : HolAction G Y := (action_chart_criterion G Y).mpr hact
  change SplitInjective B (effectiveRep hg h) (fieldRep hg h) (holTauHat B hg h)
  let _ : FiniteDimensional ℂ (Effective h) :=
    FiniteDimensional.of_injective (tauHat0 h) (tauHat0_injective h)
  obtain ⟨r, hr, hrG, _⟩ := productSplitting S hg h red
  refine ⟨associatedHol B (effectiveRep hg h), associatedHol B (fieldRep hg h),
    inducedHol B (effectiveRep hg h) (fieldRep hg h) (tauHat0 h) (tauIntertwines hg h),
    ?_, ?_⟩
  · intro s x y e
    apply Subtype.ext
    funext p
    apply tauHat0_injective h
    exact congrArg (fun w : Fiber B (fieldRep hg h) s => w.val p) e
  · refine ⟨induced B (fieldRep hg h) (effectiveRep hg h) r hrG,
      inducedHol B (fieldRep hg h) (effectiveRep hg h) r hrG, ?_⟩
    intro s
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext p
    exact hr (x.val p)

end Application

end NzLean.ComplexGeometry.HolomorphicTau

end
