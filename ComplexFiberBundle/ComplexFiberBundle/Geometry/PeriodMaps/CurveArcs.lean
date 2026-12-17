import ComplexFiberBundle.Geometry.PeriodMaps.SingularPathSubdivision
import Mathlib.Tactic.Abel
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Li–Sheng, Nonlinear harmonic bundles, Theorem 6.32, rank-one case.
The integral period comparison uses singular one-cycles modulo two-boundaries.
Here we construct this group and prove that endpoint corrections vanish on it. -/

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X]
variable {A : Type v} [AddCommGroup A]

/-- An additive assignment on paths respecting the three oriented faces
of each singular triangle descends to one-chains modulo two-boundaries. -/
def descendPaths (f : C(I, X) → A)
    (hf : ∀ S : C(Triangle, X), f (S.comp face1) =
      f (S.comp face2) + f (S.comp face0)) : PathQuotient X →+ A := by
  have hzero : (FreeAbelianGroup.lift f).comp (boundaryTwo X) = 0 := by
    ext S
    simp only [AddMonoidHom.comp_apply, boundaryTwo,
      FreeAbelianGroup.lift_apply_of, map_add, map_sub,
      AddMonoidHom.zero_apply, hf S]
    abel
  refine QuotientAddGroup.lift (boundaryTwo X).range
    (FreeAbelianGroup.lift f) ?_
  rintro _ ⟨c, rfl⟩
  exact DFunLike.congr_fun hzero c

theorem descendPaths_pathClass (f : C(I, X) → A)
    (hf : ∀ S : C(Triangle, X), f (S.comp face1) =
      f (S.comp face2) + f (S.comp face0)) (p : C(I, X)) :
    descendPaths f hf (pathClass p) = f p := by
  change FreeAbelianGroup.lift f (FreeAbelianGroup.of p) = f p
  exact FreeAbelianGroup.lift_apply_of _ _

/-- The singular boundary in degree one, descended through the image
of the degree-two boundary. The terminal endpoint has positive sign. -/
def endpointBoundary (X : Type u) [TopologicalSpace X] :
    PathQuotient X →+ FreeAbelianGroup X := by
  refine descendPaths (fun p : C(I, X) =>
    FreeAbelianGroup.of (p 1) - FreeAbelianGroup.of (p 0)) ?_
  intro S
  have e10 : face1 0 = face2 0 := by rfl
  have e11 : face1 1 = face0 1 := by
    apply Subtype.ext
    change ((1 : ℝ) - 1, (0 : ℝ), (1 : ℝ)) =
      ((0 : ℝ), (1 : ℝ) - 1, (1 : ℝ))
    rw [sub_self]
  have e21 : face2 1 = face0 0 := by
    apply Subtype.ext
    change ((1 : ℝ) - 1, (1 : ℝ), (0 : ℝ)) =
      ((0 : ℝ), (1 : ℝ) - 0, (0 : ℝ))
    rw [sub_self, sub_zero]
  simp only [ContinuousMap.comp_apply, e10, e11, e21]
  abel

theorem endpointBoundary_pathClass (p : C(I, X)) :
    endpointBoundary X (pathClass p) =
      FreeAbelianGroup.of (p 1) - FreeAbelianGroup.of (p 0) := by
  unfold endpointBoundary
  exact descendPaths_pathClass _ _ p

/-- Integral singular first homology, realized as the kernel of the
induced boundary on the quotient of one-chains by two-boundaries. -/
abbrev IntegralH1 (X : Type u) [TopologicalSpace X] :=
  ↥((endpointBoundary X).ker)

theorem pathQuotient_ext {F G : PathQuotient X →+ A}
    (h : ∀ p : C(I, X), F (pathClass p) = G (pathClass p)) : F = G := by
  let q := QuotientAddGroup.mk' (boundaryTwo X).range
  have he : F.comp q = G.comp q := by
    ext p
    exact h p
  apply DFunLike.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro c
  exact DFunLike.congr_fun he c

theorem eq_on_integralH1 (F G : PathQuotient X →+ A) (u : X → A)
    (h : ∀ p : C(I, X), F (pathClass p) =
      G (pathClass p) - u (p 1) + u (p 0))
    (z : IntegralH1 X) : F z.val = G z.val := by
  have he : F = G - (FreeAbelianGroup.lift u).comp (endpointBoundary X) := by
    apply pathQuotient_ext
    intro p
    change F (pathClass p) = G (pathClass p) -
      FreeAbelianGroup.lift u (endpointBoundary X (pathClass p))
    rw [endpointBoundary_pathClass, map_sub,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, h p]
    abel
  have hz : endpointBoundary X z.val = 0 := z.property
  rw [he]
  change G z.val - FreeAbelianGroup.lift u (endpointBoundary X z.val) = G z.val
  rw [hz, map_zero, sub_zero]

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped unitInterval

universe u

variable {X : Type u} [TopologicalSpace X]

private def lowerTriangle : C(Triangle, I × I) where
  toFun s := (triangleTime 0 1 1 s, triangleTime 0 0 1 s)
  continuous_toFun := by fun_prop

private theorem lowerTriangle_face0 (t : I) :
    lowerTriangle (face0 t) = (1, t) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [lowerTriangle, triangleTime, face0]

private theorem lowerTriangle_face1 (t : I) :
    lowerTriangle (face1 t) = (t, t) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [lowerTriangle, triangleTime, face1]

private theorem lowerTriangle_face2 (t : I) :
    lowerTriangle (face2 t) = (t, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [lowerTriangle, triangleTime, face2]

private theorem diagonal_relation (H : C(I × I, X)) (p q : C(I, X))
    (hp : ∀ t : I, H (t, 0) = p t)
    (hq : ∀ t : I, H (1, t) = q t) :
    pathClass (⟨fun t => H (t, t), by fun_prop⟩ : C(I, X)) =
      pathClass p + pathClass q := by
  let S := H.comp lowerTriangle
  have e0 : S.comp face0 = q := by
    apply ContinuousMap.ext
    intro t
    change H (lowerTriangle (face0 t)) = q t
    rw [lowerTriangle_face0, hq]
  have e1 : S.comp face1 =
      (⟨fun t => H (t, t), by fun_prop⟩ : C(I, X)) := by
    apply ContinuousMap.ext
    intro t
    change H (lowerTriangle (face1 t)) = H (t, t)
    rw [lowerTriangle_face1]
  have e2 : S.comp face2 = p := by
    apply ContinuousMap.ext
    intro t
    change H (lowerTriangle (face2 t)) = p t
    rw [lowerTriangle_face2, hp]
  simpa only [e0, e1, e2] using faceRelation S

theorem square_relation (H : C(I × I, X))
    (bottom right left top : C(I, X))
    (hb : ∀ t : I, H (t, 0) = bottom t)
    (hr : ∀ t : I, H (1, t) = right t)
    (hl : ∀ t : I, H (0, t) = left t)
    (ht : ∀ t : I, H (t, 1) = top t) :
    pathClass bottom + pathClass right = pathClass left + pathClass top := by
  let K : C(I × I, X) := ⟨fun s => H (s.2, s.1), by fun_prop⟩
  exact (diagonal_relation H bottom right hb hr).symm.trans
    (diagonal_relation K left top hl ht)

/-- An endpoint primitive on a subset for the universal singular path class. -/
def IsPathPrimitive (U : Set X) (w : X → PathQuotient X) : Prop :=
  ∀ p : C(I, X), (∀ t : I, p t ∈ U) →
    pathClass p = w (p 1) - w (p 0)

theorem primitive_of_contraction {U : Set X} (H : C(I × ↥U, X))
    (h0 : ∀ x y : U, H (0, x) = H (0, y))
    (h1 : ∀ x : U, H (1, x) = x.val) :
    ∃ w : X → PathQuotient X, IsPathPrimitive U w := by
  classical
  let radial (x : U) : C(I, X) := ⟨fun t => H (t, x), by fun_prop⟩
  let w : X → PathQuotient X := fun x =>
    if hx : x ∈ U then pathClass (radial ⟨x, hx⟩) else 0
  refine ⟨w, ?_⟩
  intro p hp
  let q : C(I, ↥U) := ⟨fun t => ⟨p t, hp t⟩, by fun_prop⟩
  let K : C(I × I, X) := ⟨fun s => H (s.1, q s.2), by fun_prop⟩
  have hw (t : I) : w (p t) = pathClass (radial (q t)) := by
    change (if hx : p t ∈ U then pathClass (radial ⟨p t, hx⟩) else 0) = _
    rw [dite_eq_left (hp t)]
    rfl
  have e := square_relation K (radial (q 0)) p
    (ContinuousMap.const I (H (0, q 0))) (radial (q 1))
    (fun _ => rfl) (fun t => h1 (q t))
    (fun t => h0 (q t) (q 0)) (fun _ => rfl)
  rw [pathClass_const, zero_add] at e
  rw [hw 1, hw 0, eq_sub_iff_add_eq, add_comm]
  exact e

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped unitInterval

universe u v w

variable {X : Type u} [TopologicalSpace X]
variable {A : Type v} [AddCommGroup A]

private theorem affineTime_left (a b : I) : affineTime a b 0 = a := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * a.val + 0 * b.val = a.val
  rw [sub_zero, one_mul, zero_mul, add_zero]

private theorem affineTime_right (a b : I) : affineTime a b 1 = b := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * a.val + 1 * b.val = b.val
  rw [sub_self, zero_mul, zero_add, one_mul]

private theorem affineTime_same (a t : I) : affineTime a a t = a := by
  apply Subtype.ext
  change (1 - t.val) * a.val + t.val * a.val = a.val
  rw [sub_mul, one_mul, sub_add_cancel]

theorem endpoint_formula_of_local (F : PathQuotient X →+ A) (u : X → A)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ q : C(I, X), (∀ t : I, q t ∈ U) →
        F (pathClass q) = u (q 1) - u (q 0))
    (p : C(I, X)) : F (pathClass p) = u (p 1) - u (p 0) := by
  let D : I → A := fun a => F (pathClass (subpath p 0 a)) - u (p a)
  have locally (a : I) : ∃ V : Set I, IsOpen V ∧ a ∈ V ∧
      ∀ b ∈ V, D b = D a := by
    obtain ⟨U, hU, ha, hpath⟩ := h (p a)
    let g : I × I → X := fun s => p (affineTime a s.1 s.2)
    have htime : Continuous (fun s : I × I => affineTime a s.1 s.2) := by
      apply Continuous.subtype_mk
      change Continuous (fun s : I × I =>
        (1 - s.2.val) * a.val + s.2.val * s.1.val)
      fun_prop
    have hg : Continuous g := p.continuous.comp htime
    let bad : Set (I × I) := g ⁻¹' Uᶜ
    have hbad : IsClosed bad := hU.isClosed_compl.preimage hg
    refine ⟨(Prod.fst '' bad)ᶜ, (hbad.isCompact.image continuous_fst).isClosed.isOpen_compl, ?_, ?_⟩
    · rintro ⟨⟨b, t⟩, hbt, hab⟩
      change b = a at hab
      subst b
      change p (affineTime a a t) ∉ U at hbt
      rw [affineTime_same] at hbt
      exact hbt ha
    · intro b hb
      have hseg : ∀ t : I, subpath p a b t ∈ U := by
        intro t
        by_contra ht
        exact hb ⟨(b, t), ht, rfl⟩
      have hs := hpath (subpath p a b) hseg
      have e0 : subpath p a b 0 = p a := congrArg p (affineTime_left a b)
      have e1 : subpath p a b 1 = p b := congrArg p (affineTime_right a b)
      rw [e0, e1] at hs
      unfold D
      rw [subpath_add p 0 a b, map_add, hs]
      abel
  have hopen (s : Set A) : IsOpen (D ⁻¹' s) := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨V, hV, haV, hlocal⟩ := locally a
    refine Filter.mem_of_superset (hV.mem_nhds haV) ?_
    intro b hb
    change D b ∈ s
    rw [hlocal b hb]
    exact ha
  have he : D 1 = D 0 := by
    by_contra hne
    let s : Set A := {D 0}
    have hc : (Set.univ : Set I) ⊆ (D ⁻¹' s) ∪ (D ⁻¹' sᶜ) := by
      intro t _
      exact Classical.em (D t ∈ s)
    have hleft : (Set.univ ∩ (D ⁻¹' s)).Nonempty :=
      ⟨0, Set.mem_univ _, rfl⟩
    have hright : (Set.univ ∩ (D ⁻¹' sᶜ)).Nonempty :=
      ⟨1, Set.mem_univ _, hne⟩
    obtain ⟨t, _, ht, ht'⟩ := isPreconnected_univ
      (D ⁻¹' s) (D ⁻¹' sᶜ) (hopen s) (hopen sᶜ) hc hleft hright
    exact ht' ht
  unfold D at he
  rw [subpath_zero_one, subpath_self, map_zero] at he
  calc
    F (pathClass p) = (F (pathClass p) - u (p 1)) + u (p 1) :=
      (sub_add_cancel _ _).symm
    _ = (0 - u (p 0)) + u (p 1) := by rw [he]
    _ = u (p 1) - u (p 0) := by abel

theorem integralH1_mem_of_cover {ι : Type w} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x : X, ∃ i, x ∈ U i)
    (w : ι → X → PathQuotient X) (hw : ∀ i, IsPathPrimitive (U i) (w i))
    (G : AddSubgroup (PathQuotient X))
    (hd : ∀ i j x, x ∈ U i → x ∈ U j → w i x - w j x ∈ G)
    (z : IntegralH1 X) : z.val ∈ G := by
  classical
  let idx : X → ι := fun x => Classical.choose (hc x)
  have hidx (x : X) : x ∈ U (idx x) := Classical.choose_spec (hc x)
  let Q := QuotientAddGroup.mk' G
  have hker : Q.ker = G := by
    unfold Q
    rw [QuotientAddGroup.ker_mk']
  let u : X → (PathQuotient X ⧸ G) := fun x => Q (w (idx x) x)
  have hcomp (i : ι) (x : X) (hx : x ∈ U i) : Q (w i x) = u x := by
    apply sub_eq_zero.mp
    change Q (w i x) - Q (w (idx x) x) = 0
    rw [← map_sub, ← AddMonoidHom.mem_ker, hker]
    exact hd i (idx x) x hx (hidx x)
  have hQ (p : C(I, X)) : Q (pathClass p) = u (p 1) - u (p 0) := by
    apply endpoint_formula_of_local Q u _ p
    intro x
    refine ⟨U (idx x), ho _, hidx x, ?_⟩
    intro q hq
    rw [hw (idx x) q hq, map_sub, hcomp _ _ (hq 1), hcomp _ _ (hq 0)]
  have hz := eq_on_integralH1 Q 0 (fun x => -u x) (by
    intro p
    rw [hQ p, AddMonoidHom.zero_apply]
    abel) z
  rw [← hker, AddMonoidHom.mem_ker]
  exact hz

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X]

def HasLocalContractions (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ H : C(I × ↥V, X), (∀ y : V, H (0, y) = x) ∧
        (∀ y : V, H (1, y) = y.val) ∧
        ∀ (t : I) (y : V), H (t, y) ∈ U

private theorem finite_image_of_local_eq {B : Type v} (f : X → B)
    {K : Set X} (hK : IsCompact K)
    (h : ∀ x : K, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧
      ∀ y ∈ V, f y = f x.val) : (f '' K).Finite := by
  classical
  obtain ⟨V, hV⟩ := Classical.axiomOfChoice h
  have hc : K ⊆ ⋃ x : K, V x := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).2.1⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun x => (hV x).1) hc
  refine (s.finite_toSet.image (fun x : K => f x.val)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hxs, hyx⟩ := Set.mem_iUnion.mp hx
  exact ⟨x, hxs, ((hV x).2.2 y hyx).symm⟩

theorem finite_primitive_difference (hl : HasLocalContractions X)
    {U V K : Set X} (hoU : IsOpen U) (hoV : IsOpen V)
    (hK : IsCompact K) (hKU : K ⊆ U) (hKV : K ⊆ V)
    {w v : X → PathQuotient X} (hw : IsPathPrimitive U w)
    (hv : IsPathPrimitive V v) :
    ((fun x => w x - v x) '' K).Finite := by
  apply finite_image_of_local_eq _ hK
  intro x
  obtain ⟨W, hoW, hxW, H, h0, h1, hH⟩ :=
    hl x.val (U ∩ V) (hoU.inter hoV) ⟨hKU x.property, hKV x.property⟩
  refine ⟨W, hoW, hxW, ?_⟩
  intro y hy
  let a : W := ⟨y, hy⟩
  let p : C(I, X) := ⟨fun t => H (t, a), by fun_prop⟩
  have e0 : p 0 = x.val := h0 a
  have e1 : p 1 = y := h1 a
  have e := (hw p (fun t => (hH t a).1)).symm.trans
    (hv p (fun t => (hH t a).2))
  rw [e0, e1] at e
  change w y - v y = w x.val - v x.val
  calc
    w y - v y = (w y - w x.val) - (v y - v x.val) +
        (w x.val - v x.val) := by abel
    _ = w x.val - v x.val := by rw [e, sub_self, zero_add]

theorem integralH1_finite_bound [CompactSpace X] [T2Space X]
    (hl : HasLocalContractions X) :
    ∃ s : Set (PathQuotient X), s.Finite ∧
      ∀ z : IntegralH1 X, z.val ∈ AddSubgroup.closure s := by
  classical
  have hlocal (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ w : X → PathQuotient X, IsPathPrimitive U w := by
    obtain ⟨U, ho, hx, H, h0, h1, _⟩ :=
      hl x Set.univ isOpen_univ (Set.mem_univ x)
    exact ⟨U, ho, hx, primitive_of_contraction H
      (fun a b => (h0 a).trans (h0 b).symm) h1⟩
  obtain ⟨U, hU⟩ := Classical.axiomOfChoice hlocal
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice (fun x => (hU x).2.2)
  have hshrink (x : X) : ∃ K : Set X, x ∈ interior K ∧
      IsClosed K ∧ K ⊆ U x := by
    obtain ⟨K, hK, hc, hs⟩ := exists_mem_nhds_isClosed_subset
      ((hU x).1.mem_nhds (hU x).2.1)
    exact ⟨K, mem_interior_iff_mem_nhds.mpr hK, hc, hs⟩
  obtain ⟨K, hK⟩ := Classical.axiomOfChoice hshrink
  have hc : (Set.univ : Set X) ⊆ ⋃ x : X, interior (K x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (hK x).1⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior) hc
  let D (i j : ↥t) : Set (PathQuotient X) :=
    (fun x => w i.val x - w j.val x) '' (K i.val ∩ K j.val)
  have hD (i j : ↥t) : (D i j).Finite := by
    exact finite_primitive_difference hl (hU i.val).1 (hU j.val).1
      (((hK i.val).2.1.inter (hK j.val).2.1).isCompact)
      (fun _ hx => (hK i.val).2.2 hx.1)
      (fun _ hx => (hK j.val).2.2 hx.2) (hw i.val) (hw j.val)
  let s : Set (PathQuotient X) := ⋃ i : ↥t, ⋃ j : ↥t, D i j
  have hs : s.Finite := Set.finite_iUnion fun i =>
    Set.finite_iUnion fun j => hD i j
  refine ⟨s, hs, ?_⟩
  have hcover (x : X) : ∃ i : ↥t, x ∈ interior (K i.val) := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i, hit⟩, hxi⟩
  have hprim (i : ↥t) : IsPathPrimitive (interior (K i.val)) (w i.val) := by
    intro p hp
    exact hw i.val p (fun a => (hK i.val).2.2 (interior_subset (hp a)))
  apply integralH1_mem_of_cover (fun i : ↥t => interior (K i.val))
    (fun _ => isOpen_interior) hcover (fun i => w i.val) hprim
    (AddSubgroup.closure s)
  intro i j x hi hj
  apply AddSubgroup.subset_closure
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
    ⟨x, ⟨interior_subset hi, interior_subset hj⟩, rfl⟩⟩⟩

theorem integralH1_finite [CompactSpace X] [T2Space X]
    (hl : HasLocalContractions X) : Module.Finite ℤ (IntegralH1 X) := by
  obtain ⟨s, hs, hz⟩ := integralH1_finite_bound hl
  let S : Submodule ℤ (PathQuotient X) := Submodule.span ℤ s
  have hle : AddSubgroup.closure s ≤ S.toAddSubgroup := by
    intro x hx
    change x ∈ S
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact S.zero_mem
    | add a b _ _ ha hb => exact S.add_mem ha hb
    | neg a _ ha => exact S.neg_mem ha
  let _ : Module.Finite ℤ ↥S := by
    unfold S
    apply Module.Finite.span_of_finite
    exact hs
  let f : IntegralH1 X →ₗ[ℤ] ↥S :=
    { toFun := fun z => ⟨z.val, hle (hz z)⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun y : ↥S => y.val) hab
  let _ : IsNoetherian ℤ ↥S :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ ↥S
  exact Module.Finite.of_injective f hf

open scoped Topology

theorem chartedSpace_hasLocalContractions [ChartedSpace ℂ X] :
    HasLocalContractions X := by
  intro x U ho hx
  let e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hxt : e x ∈ e.target := e.map_source hxs
  have he : ContinuousAt e x :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hxs)
  have hi : ContinuousAt e.symm (e x) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hxt)
  have hu : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    apply hi.preimage_mem_nhds
    apply ho.mem_nhds
    rw [e.left_inv hxs]
    exact hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds hxt) hu)
  let V := interior (e.source ∩ e ⁻¹' Metric.ball (e x) r)
  have hxV : x ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.inter_mem (e.open_source.mem_nhds hxs)
      (he.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  have hy (y : ↥V) : y.val ∈ e.source ∧ e y.val ∈ Metric.ball (e x) r :=
    interior_subset y.property
  let L : I × ↥V → ℂ := fun s =>
    e x + (s.1.val : ℂ) * (e s.2.val - e x)
  have hcoord : Continuous (fun s : I × ↥V => e s.2.val) := by
    have hrestr : Continuous (fun y : ↥V => e y.val) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (e.continuousOn.continuousAt
        (e.open_source.mem_nhds (hy y).1)).comp continuous_subtype_val.continuousAt
    exact hrestr.comp continuous_snd
  have hL : Continuous L := by
    have ht : Continuous (fun s : I × ↥V => (s.1.val : ℂ)) := by fun_prop
    have hc : Continuous (fun _ : I × ↥V => e x) := continuous_const
    exact hc.add (ht.mul (hcoord.sub hc))
  have hmem (s : I × ↥V) : L s ∈ Metric.ball (e x) r := by
    have hd := Metric.mem_ball.mp (hy s.2).2
    rw [dist_eq_norm] at hd
    apply Metric.mem_ball.mpr
    unfold L
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg s.1.property.1]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) s.1.property.2) hd
  let H : C(I × ↥V, X) :=
    ⟨fun s => e.symm (L s), by
      apply continuous_iff_continuousAt.mpr
      intro s
      exact (e.symm.continuousOn.continuousAt
        (e.open_target.mem_nhds (hball (hmem s)).1)).comp hL.continuousAt⟩
  refine ⟨V, isOpen_interior, hxV, H, ?_, ?_, ?_⟩
  · intro y
    change e.symm (e x + ((0 : ℝ) : ℂ) * (e y.val - e x)) = x
    rw [Complex.ofReal_zero, zero_mul, add_zero, e.left_inv hxs]
  · intro y
    change e.symm (e x + ((1 : ℝ) : ℂ) * (e y.val - e x)) = y.val
    rw [Complex.ofReal_one, one_mul, add_comm, sub_add_cancel,
      e.left_inv (hy y).1]
  · intro t y
    exact (hball (hmem (t, y))).2

/-- Finite generation of integral singular first homology in the curve
setting of Li–Sheng, Theorem 6.32. This includes disconnected and empty
curves and does not require a choice of basepoint. -/
theorem curve_integralH1_finite [ChartedSpace ℂ X] [CompactSpace X]
    [T2Space X] : Module.Finite ℤ (IntegralH1 X) :=
  integralH1_finite chartedSpace_hasLocalContractions

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

universe u v

variable {E : Type u} {F : Type v}

/-- The oriented face-to-edge incidence homomorphism in coefficient
coordinates. For finite index sets these are integral chain groups. -/
def faceIncidence (pos neg : E → F) : (F → ℤ) →+ (E → ℤ) where
  toFun a e := a (pos e) - a (neg e)
  map_zero' := by
    funext e
    exact sub_self (0 : ℤ)
  map_add' := by
    intro a b
    funext e
    change (a (pos e) + b (pos e)) - (a (neg e) + b (neg e)) =
      (a (pos e) - a (neg e)) + (b (pos e) - b (neg e))
    abel

theorem faceIncidence_div (pos neg : E → F) (n : ℤ) (hn : n ≠ 0)
    (a : F → ℤ) (c : E → ℤ) (h : faceIncidence pos neg a = n • c) :
    faceIncidence pos neg (fun f => a f / n) = c := by
  funext e
  have he := congrFun h e
  change a (pos e) - a (neg e) = n • (c e) at he
  rw [zsmul_eq_mul] at he
  have ha : a (pos e) = a (neg e) + n * c e := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp he
  change a (pos e) / n - a (neg e) / n = c e
  rw [ha, Int.add_mul_ediv_left _ _ hn, add_sub_cancel_left]

/-- The oriented incidence image is saturated. In particular the
entire edge group modulo face boundaries is torsion-free, so the same
holds for its subgroup of cycles. -/
theorem incidenceQuotient_torsionFree (pos neg : E → F)
    (n : ℤ) (hn : n ≠ 0)
    (z : (E → ℤ) ⧸ (faceIncidence pos neg).range)
    (hz : n • z = 0) : z = 0 := by
  let q := QuotientAddGroup.mk' (faceIncidence pos neg).range
  have hker : q.ker = (faceIncidence pos neg).range := by
    unfold q
    rw [QuotientAddGroup.ker_mk']
  revert hz
  refine Quotient.inductionOn z ?_
  intro c hc
  change n • q c = 0 at hc
  rw [← map_zsmul, ← AddMonoidHom.mem_ker, hker] at hc
  obtain ⟨a, ha⟩ := hc
  change q c = 0
  rw [← AddMonoidHom.mem_ker, hker]
  exact ⟨fun f => a f / n, faceIncidence_div pos neg n hn a c ha⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology unitInterval

universe u v w

variable {X : Type u} [TopologicalSpace X]
variable {A : Type v} [AddCommGroup A]
variable {ι : Type w}

/-- Changes of potential are locally constant on each overlap. -/
def CompatiblePotentials (U : ι → Set X) (w : ι → X → A) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x,
    w i y - w i x = w j y - w j x

/-- A primitive along a particular path, expressed in every available
local potential at each parameter value. -/
def PathPotential (U : ι → Set X) (w : ι → X → A)
    (p : C(I, X)) (d : I → A) : Prop :=
  ∀ t i, p t ∈ U i → ∀ᶠ s in 𝓝 t,
    d s - d t = w i (p s) - w i (p t)

private theorem interval_propagate (P : I → Prop) (h0 : P 0)
    (hl : ∀ a : I, ∀ᶠ b in 𝓝 a, P b ↔ P a) : P 1 := by
  by_contra h1
  let S : Set I := {t | P t}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change ∀ᶠ b in 𝓝 a, P b
    exact (hl a).mono fun _ hb => hb.mpr ha
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change ∀ᶠ b in 𝓝 a, ¬ P b
    exact (hl a).mono fun _ hb h => ha (hb.mp h)
  have hcover : (Set.univ : Set I) ⊆ S ∪ Sᶜ := by
    intro a _
    exact Classical.em (a ∈ S)
  obtain ⟨a, _, ha, ha'⟩ := isPreconnected_univ S Sᶜ hs hc hcover
    ⟨0, Set.mem_univ _, h0⟩ ⟨1, Set.mem_univ _, h1⟩
  exact ha' ha

private theorem interval_ball_between {a b c t : I} {r : ℝ}
    (hb : b ∈ Metric.ball a r) (hc : c ∈ Metric.ball a r)
    (hbt : b ≤ t) (htc : t ≤ c) : t ∈ Metric.ball a r := by
  change dist b.val a.val < r at hb
  change dist c.val a.val < r at hc
  change dist t.val a.val < r
  rw [Real.dist_eq, abs_lt] at hb hc ⊢
  exact ⟨lt_of_lt_of_le hb.1 (sub_le_sub (show b.val ≤ t.val from hbt) le_rfl),
    lt_of_le_of_lt (sub_le_sub (show t.val ≤ c.val from htc) le_rfl) hc.2⟩

/-- Local increments integrate along every singular path. A primitive
on an initial interval extends across a nearby cut by translating the
potential of a single chart. The two definitions agree locally at the cut. -/
theorem exists_pathPotential (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : X, ∃ i, x ∈ U i) (w : ι → X → A)
    (hw : CompatiblePotentials U w) (p : C(I, X)) :
    ∃ d : I → A, PathPotential U w p d := by
  classical
  have pull (t : I) (i j : ι) (hi : p t ∈ U i) (hj : p t ∈ U j) :
      ∀ᶠ s in 𝓝 t, w i (p s) - w i (p t) = w j (p s) - w j (p t) := by
    have hp : ContinuousAt p t := p.continuous.continuousAt
    exact Filter.Tendsto.eventually hp (hw i j (p t) hi hj)
  let R : I → Prop := fun b => ∃ d : I → A, ∀ t : I, t ≤ b →
    ∀ j, p t ∈ U j → ∀ᶠ s in 𝓝 t,
      d s - d t = w j (p s) - w j (p t)
  have h0 : R 0 := by
    obtain ⟨i, hi⟩ := hc (p 0)
    refine ⟨fun t => w i (p t), ?_⟩
    intro t ht j hj
    have he : t = 0 := le_antisymm ht (show (0 : I) ≤ t from t.property.1)
    subst t
    exact pull 0 i j hi hj
  have hl (a : I) : ∀ᶠ b in 𝓝 a, R b ↔ R a := by
    obtain ⟨i, hi⟩ := hc (p a)
    have hp : ContinuousAt p a := p.continuous.continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hp.preimage_mem_nhds ((ho i).mem_nhds hi))
    have extend (b c : I) (hb : b ∈ Metric.ball a r)
        (hc' : c ∈ Metric.ball a r) (hR : R b) : R c := by
      obtain ⟨d, hd⟩ := hR
      let e : I → A := fun s =>
        if s ≤ b then d s else d b + (w i (p s) - w i (p b))
      refine ⟨e, ?_⟩
      intro t ht j hj
      rcases lt_trichotomy t b with htb | htb | hbt
      · filter_upwards [Iio_mem_nhds htb, hd t htb.le j hj] with s hs he
        have hsb : s ≤ b := le_of_lt (show s < b from hs)
        simp only [e, ite_eq_left hsb, ite_eq_left htb.le]
        exact he
      · subst t
        have hbi : p b ∈ U i := hball hb
        filter_upwards [hd b le_rfl i hbi, hd b le_rfl j hj] with s hsi hsj
        unfold e
        rw [ite_eq_left (le_refl b)]
        split
        · exact hsj
        · rw [← hsi, add_comm (d b), sub_add_cancel]
          exact hsj
      · have hti : p t ∈ U i :=
          hball (interval_ball_between hb hc' hbt.le ht)
        filter_upwards [Ioi_mem_nhds hbt, pull t i j hti hj] with s hs he
        have hsb : ¬ s ≤ b := not_le.mpr (show b < s from hs)
        simp only [e, ite_eq_right hsb, ite_eq_right (not_le.mpr hbt)]
        rw [← he]
        abel
    filter_upwards [Metric.ball_mem_nhds a hr] with b hb
    exact ⟨extend b a hb (Metric.mem_ball_self hr),
      extend a b (Metric.mem_ball_self hr) hb⟩
  obtain ⟨d, hd⟩ := interval_propagate R h0 hl
  exact ⟨d, fun t i hi => hd t (show t ≤ (1 : I) from t.property.2) i hi⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology unitInterval

universe u v w

variable {X : Type u} [TopologicalSpace X]
variable {A : Type v} [AddCommGroup A]
variable {ι : Type w}

private theorem exchange_sub {a b c d : A} (h : a - b = c - d) :
    a - c = b - d := by
  calc
    a - c = (a - b) - c + b := by abel
    _ = b - d := by rw [h]; abel

private theorem potential_strip (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (w : ι → X → A) (p : I → C(I, X))
    (hp : Continuous (fun z : I × I => p z.1 z.2))
    (d : I → I → A) (hd : ∀ b, PathPotential U w (p b) (d b))
    (a t : I) (i : ι) (hi : p a t ∈ U i) :
    ∃ W : Set (I × I), IsOpen W ∧ (a, t) ∈ W ∧
      ∀ b s : I, (b, s) ∈ W → p b s ∈ U i ∧
        d b s - d b t = w i (p b s) - w i (p b t) := by
  let g : (I × I) × I → I × I := fun z =>
    (z.1.1, affineTime t z.1.2 z.2)
  have htime : Continuous (fun z : (I × I) × I =>
      affineTime t z.1.2 z.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun z : (I × I) × I =>
      (1 - z.2.val) * t.val + z.2.val * z.1.2.val)
    fun_prop
  have hg : Continuous g := by
    unfold g
    exact continuous_fst.fst.prodMk htime
  let H : I × I → X := fun z => p z.1 z.2
  let bad : Set ((I × I) × I) := (H ∘ g) ⁻¹' (U i)ᶜ
  have hbad : IsClosed bad :=
    (ho i).isClosed_compl.preimage (hp.comp hg)
  refine ⟨(Prod.fst '' bad)ᶜ,
    (hbad.isCompact.image continuous_fst).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨⟨⟨b, s⟩, r⟩, hbad', he⟩
    change (b, s) = (a, t) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    change p b (affineTime s s r) ∉ U i at hbad'
    rw [affineTime_same] at hbad'
    exact hbad' hi
  · intro b s hs
    let l := affineTime t s
    have hseg (r : I) : p b (l r) ∈ U i := by
      by_contra h
      exact hs ⟨((b, s), r), h, rfl⟩
    have hleft : l 0 = t := affineTime_left t s
    have hright : l 1 = s := affineTime_right t s
    refine ⟨by simpa only [hright] using hseg 1, ?_⟩
    have he : d b (l 1) - w i (p b (l 1)) =
        d b t - w i (p b t) := by
      refine interval_propagate (fun r =>
        d b (l r) - w i (p b (l r)) = d b t - w i (p b t)) ?_ ?_
      · rw [hleft]
      · intro r
        have hl : ContinuousAt l r := l.continuous.continuousAt
        filter_upwards [Filter.Tendsto.eventually hl
          (hd b (l r) i (hseg r))] with r' hr'
        have hdiff : d b (l r') - d b (l r) =
            w i (p b (l r')) - w i (p b (l r)) := hr'
        rw [exchange_sub hdiff]
    rw [hright] at he
    exact exchange_sub he

theorem pathPotential_of_cone (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : X, ∃ i, x ∈ U i) (w : ι → X → A)
    (hw : CompatiblePotentials U w) (p : I → C(I, X))
    (hp : Continuous (fun z : I × I => p z.1 z.2))
    (hbase : ∀ a b : I, p a 0 = p b 0)
    (q : C(I, X)) (hend : ∀ b : I, p b 1 = q b)
    (d : I → I → A) (hd : ∀ b, PathPotential U w (p b) (d b)) :
    PathPotential U w q (fun b => d b 1 - d b 0) := by
  intro a
  let D (i : ι) (b t : I) := d b t - d b 0 - w i (p b t)
  let P (t : I) := ∀ i, p a t ∈ U i →
    ∀ᶠ b in 𝓝 a, D i b t = D i a t
  have test (t : I) (i : ι) (hi : p a t ∈ U i) :
      P t ↔ ∀ᶠ b in 𝓝 a, D i b t = D i a t := by
    constructor
    · intro h
      exact h i hi
    · intro h j hj
      have ht : Continuous (fun b : I => p b t) :=
        hp.comp (show Continuous (fun b : I => (b, t)) by fun_prop)
      have ht' : ContinuousAt (fun b : I => p b t) a := ht.continuousAt
      filter_upwards [h, Filter.Tendsto.eventually ht'
        (hw i j (p a t) hi hj)] with b hb hij
      have he : (d b t - d b 0) - (d a t - d a 0) =
          w i (p b t) - w i (p a t) := exchange_sub hb
      exact exchange_sub (he.trans hij)
  have hzero : P 0 := by
    intro i _
    filter_upwards with b
    unfold D
    rw [sub_self, sub_self, hbase b a]
  have hlocal (t : I) : ∀ᶠ s in 𝓝 t, P s ↔ P t := by
    obtain ⟨i, hi⟩ := hc (p a t)
    obtain ⟨W, hW, hat, hstrip⟩ :=
      potential_strip U ho w p hp d hd a t i hi
    have vertical : ContinuousAt (fun s : I => (a, s)) t := by fun_prop
    filter_upwards [vertical.preimage_mem_nhds (hW.mem_nhds hat)] with s hs
    have has : (a, s) ∈ W := hs
    rw [test s i (hstrip a s has).1, test t i hi]
    have stable (b : I) (hb : (b, s) ∈ W) : D i b s = D i b t := by
      unfold D
      apply exchange_sub
      calc
        (d b s - d b 0) - (d b t - d b 0) = d b s - d b t := by abel
        _ = w i (p b s) - w i (p b t) := (hstrip b s hb).2
    have horizontal : ContinuousAt (fun b : I => (b, s)) a := by fun_prop
    have hn := horizontal.preimage_mem_nhds (hW.mem_nhds has)
    constructor
    · intro h
      filter_upwards [h, hn] with b hb hm
      exact (stable b hm).symm.trans (hb.trans (stable a has))
    · intro h
      filter_upwards [h, hn] with b hb hm
      exact (stable b hm).trans (hb.trans (stable a has).symm)
  have h1 := interval_propagate P hzero hlocal
  intro i hi
  have hi' : p a 1 ∈ U i := by rw [hend]; exact hi
  filter_upwards [h1 i hi'] with b hb
  have he : (d b 1 - d b 0) - (d a 1 - d a 0) =
      w i (p b 1) - w i (p a 1) := exchange_sub hb
  rw [hend b, hend a] at he
  exact he

private def simplexFan : C(I × I, Triangle) where
  toFun z := ⟨(1 - z.2.val, z.2.val * (1 - z.1.val), z.2.val * z.1.val),
    sub_nonneg.mpr z.2.property.2,
    mul_nonneg z.2.property.1 (sub_nonneg.mpr z.1.property.2),
    mul_nonneg z.2.property.1 z.1.property.1, by
      change (1 - z.2.val) + z.2.val * (1 - z.1.val) +
        z.2.val * z.1.val = 1
      rw [add_assoc, mul_sub, mul_one, sub_add_cancel, sub_add_cancel]⟩
  continuous_toFun := by fun_prop

/-- Compatible local potentials give a homomorphism on integral singular
one-chains modulo two-boundaries, with the prescribed local increments.
The proof uses the full singular two-simplex and permits degenerate faces. -/
theorem exists_descendPotentials (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : X, ∃ i, x ∈ U i) (w : ι → X → A)
    (hw : CompatiblePotentials U w) :
    ∃ F : PathQuotient X →+ A, ∀ (i : ι) (p : C(I, X)),
      (∀ t : I, p t ∈ U i) → F (pathClass p) = w i (p 1) - w i (p 0) := by
  classical
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice
    (fun p : C(I, X) => exists_pathPotential U ho hc w hw p)
  let f : C(I, X) → A := fun p => d p 1 - d p 0
  have eval (p : C(I, X)) (e : I → A) (he : PathPotential U w p e) :
      f p = e 1 - e 0 := by
    have h : d p 1 - e 1 = d p 0 - e 0 := by
      refine interval_propagate (fun t => d p t - e t = d p 0 - e 0) rfl ?_
      intro t
      obtain ⟨i, hi⟩ := hc (p t)
      filter_upwards [hd p t i hi, he t i hi] with s hs hs'
      rw [exchange_sub (hs.trans hs'.symm)]
    exact exchange_sub h
  have htri (S : C(Triangle, X)) :
      f (S.comp face1) = f (S.comp face2) + f (S.comp face0) := by
    let p : I → C(I, X) := fun b =>
      ⟨fun t => S (simplexFan (b, t)), by fun_prop⟩
    have hp : Continuous (fun z : I × I => p z.1 z.2) :=
      S.continuous.comp simplexFan.continuous
    have hbase (a b : I) : p a 0 = p b 0 := by
      change S (simplexFan (a, 0)) = S (simplexFan (b, 0))
      apply congrArg S
      apply Subtype.ext
      simp [simplexFan]
    have hend (b : I) : p b 1 = S.comp face0 b := by
      change S (simplexFan (b, 1)) = S (face0 b)
      apply congrArg S
      apply Subtype.ext
      simp [simplexFan, face0]
    have h0 : p 0 = S.comp face2 := by
      apply ContinuousMap.ext
      intro t
      change S (simplexFan (0, t)) = S (face2 t)
      apply congrArg S
      apply Subtype.ext
      simp [simplexFan, face2]
    have h1 : p 1 = S.comp face1 := by
      apply ContinuousMap.ext
      intro t
      change S (simplexFan (1, t)) = S (face1 t)
      apply congrArg S
      apply Subtype.ext
      simp [simplexFan, face1]
    have hface : f (S.comp face0) = f (p 1) - f (p 0) :=
      eval (S.comp face0) (fun b => f (p b))
        (pathPotential_of_cone U ho hc w hw p hp hbase (S.comp face0) hend
          (fun b => d (p b)) (fun b => hd (p b)))
    rw [h0, h1] at hface
    rw [hface]
    abel
  refine ⟨descendPaths f htri, ?_⟩
  intro i p hp
  rw [descendPaths_pathClass]
  apply eval p (fun t => w i (p t))
  intro t j hj
  have ht : ContinuousAt p t := p.continuous.continuousAt
  exact Filter.Tendsto.eventually ht (hw i j (p t) (hp t) hj)

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology unitInterval

universe u v w r s

variable {X : Type u} [TopologicalSpace X]
variable {A : Type v} [AddCommGroup A]
variable {ι : Type w}

/-- Lift the differences of local singular primitives to an additive
cocycle. Its integral recovers every singular cycle after projection.
Neither connected overlaps nor a global basepoint are required. -/
theorem integralH1_factor_of_transitions
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (w : ι → X → PathQuotient X)
    (hw : ∀ i, IsPathPrimitive (U i) (w i))
    (L : A →+ PathQuotient X) (d : ι → ι → X → A)
    (hl : ∀ i j x, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, d i j y = d i j x)
    (ht : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      d i j x + d j k x = d i k x)
    (hd : ∀ i j x, x ∈ U i → x ∈ U j →
      L (d i j x) = w i x - w j x) :
    ∃ G : PathQuotient X →+ A, ∀ z : IntegralH1 X, L (G z.val) = z.val := by
  classical
  let idx : X → ι := fun x => Classical.choose (hc x)
  have hidx (x : X) : x ∈ U (idx x) := Classical.choose_spec (hc x)
  let v : ι → X → A := fun i x => d i (idx x) x
  have hv (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      v i x - v j x = d i j x := by
    exact sub_eq_iff_eq_add.mpr (ht i j (idx x) x hi hj (hidx x)).symm
  have hcompat : CompatiblePotentials U v := by
    intro i j x hi hj
    filter_upwards [(ho i).mem_nhds hi, (ho j).mem_nhds hj,
      hl i j x hi hj] with y hyi hyj he
    exact exchange_sub ((hv i j y hyi hyj).trans
      (he.trans (hv i j x hi hj).symm))
  obtain ⟨G, hG⟩ := exists_descendPotentials U ho hc v hcompat
  let u : X → PathQuotient X := fun x => w (idx x) x
  have hLv (i : ι) (x : X) (hi : x ∈ U i) :
      L (v i x) = w i x - u x := hd i (idx x) x hi (hidx x)
  refine ⟨G, ?_⟩
  intro z
  refine eq_on_integralH1 (L.comp G) (AddMonoidHom.id (PathQuotient X)) u ?_ z
  intro p
  let B : PathQuotient X →+ PathQuotient X :=
    L.comp G - AddMonoidHom.id (PathQuotient X)
  have hB : B (pathClass p) = -u (p 1) - -u (p 0) := by
    apply endpoint_formula_of_local B (fun x => -u x) _ p
    intro x
    obtain ⟨i, hi⟩ := hc x
    refine ⟨U i, ho i, hi, ?_⟩
    intro q hq
    change L (G (pathClass q)) - pathClass q = -u (q 1) - -u (q 0)
    rw [hG i q hq, map_sub, hLv i _ (hq 1), hLv i _ (hq 0), hw i q hq]
    abel
  change L (G (pathClass p)) - pathClass p = -u (p 1) - -u (p 0) at hB
  change L (G (pathClass p)) = pathClass p - u (p 1) + u (p 0)
  rw [sub_eq_iff_eq_add.mp hB]
  abel

/-- The subgroup generated by the oriented triangular relations of a
cover, allowing different edge representatives on different components
of the same overlap. Repeated indices are included. -/
def transitionRelations (U : ι → Set X) (d : ι → ι → X → A) :
    AddSubgroup A :=
  AddSubgroup.closure {a | ∃ i j k x, x ∈ U i ∧ x ∈ U j ∧ x ∈ U k ∧
    d i j x + d j k x - d i k x = a}

theorem integralH1_torsionFree_of_incidence
    {E : Type r} {F : Type s} (pos neg : E → F)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (w : ι → X → PathQuotient X)
    (hw : ∀ i, IsPathPrimitive (U i) (w i))
    (R : (E → ℤ) →+ PathQuotient X) (d : ι → ι → X → E → ℤ)
    (hl : ∀ i j x, x ∈ U i → x ∈ U j →
      ∀ᶠ y in 𝓝 x, d i j y = d i j x)
    (hd : ∀ i j x, x ∈ U i → x ∈ U j →
      R (d i j x) = w i x - w j x)
    (hrel : transitionRelations U d = (faceIncidence pos neg).range)
    (n : ℤ) (hn : n ≠ 0) (z : IntegralH1 X) (hz : n • z = 0) : z = 0 := by
  let N := (faceIncidence pos neg).range
  let Q := QuotientAddGroup.mk' N
  have hker : Q.ker = N := by
    unfold Q
    rw [QuotientAddGroup.ker_mk']
  have hzero : ∀ a ∈ N, R a = 0 := by
    intro a ha
    change a ∈ (faceIncidence pos neg).range at ha
    rw [← hrel] at ha
    unfold transitionRelations at ha
    induction ha using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨i, j, k, x, hi, hj, hk, rfl⟩ := hb
      rw [map_sub, map_add, hd i j x hi hj, hd j k x hj hk, hd i k x hi hk]
      abel
    | zero => exact map_zero R
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | neg a _ ha => rw [map_neg, ha, neg_zero]
  let L : ((E → ℤ) ⧸ N) →+ PathQuotient X :=
    QuotientAddGroup.lift N R hzero
  let t : ι → ι → X → ((E → ℤ) ⧸ N) := fun i j x => Q (d i j x)
  have hlocal (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      ∀ᶠ y in 𝓝 x, t i j y = t i j x := by
    filter_upwards [hl i j x hi hj] with y hy
    exact congrArg Q hy
  have htri (i j k : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j)
      (hk : x ∈ U k) : t i j x + t j k x = t i k x := by
    apply sub_eq_zero.mp
    unfold t
    rw [← map_add, ← map_sub, ← AddMonoidHom.mem_ker, hker]
    change d i j x + d j k x - d i k x ∈ (faceIncidence pos neg).range
    rw [← hrel]
    exact AddSubgroup.subset_closure ⟨i, j, k, x, hi, hj, hk, rfl⟩
  have hproj (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      L (t i j x) = w i x - w j x := hd i j x hi hj
  obtain ⟨G, hG⟩ := integralH1_factor_of_transitions U ho hc w hw L t
    hlocal htri hproj
  have hz' : n • z.val = 0 :=
    congrArg (fun y : IntegralH1 X => y.val) hz
  have hGz : n • G z.val = 0 := by
    rw [← map_zsmul, hz', map_zero]
  have he : G z.val = 0 := incidenceQuotient_torsionFree pos neg n hn _ hGz
  apply Subtype.ext
  change z.val = 0
  rw [← hG z, he, map_zero]

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology unitInterval

universe u w r s

variable {X : Type u} [TopologicalSpace X]

private theorem compact_neighborhood_choice [CompactSpace X] [T2Space X]
    (P : X → X → Prop) (hP : ∀ x, ∀ᶠ y in 𝓝 x, P x y) :
    ∃ r : X → X, (∀ x, P (r x) x) ∧ ∀ x, ∀ᶠ y in 𝓝 x, P (r y) x := by
  classical
  have hsmall (x : X) : ∃ K : Set X, x ∈ interior K ∧ IsClosed K ∧
      ∀ y ∈ K, P x y := by
    obtain ⟨K, hK, hc, hs⟩ := exists_mem_nhds_isClosed_subset
      (show {y : X | P x y} ∈ 𝓝 x from hP x)
    exact ⟨K, mem_interior_iff_mem_nhds.mpr hK, hc, fun _ hy => hs hy⟩
  obtain ⟨K, hK⟩ := Classical.axiomOfChoice hsmall
  have hc : (Set.univ : Set X) ⊆ ⋃ x : X, interior (K x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, (hK x).1⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior) hc
  have hsel (y : X) : ∃ i : ↥t, y ∈ K i.val := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
    obtain ⟨hit, hy⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i, hit⟩, interior_subset hy⟩
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hsel
  refine ⟨fun y => (a y).val, fun y => (hK (a y).val).2.2 y (ha y), ?_⟩
  intro x
  have havoid : ∀ᶠ y in 𝓝 x, ∀ i : ↥t, y ∈ K i.val → x ∈ K i.val := by
    refine Filter.eventually_all.mpr ?_
    intro i
    by_cases hi : x ∈ K i.val
    · exact Filter.Eventually.of_forall fun _ _ => hi
    · filter_upwards [(hK i.val).2.1.isOpen_compl.mem_nhds hi] with y hy
      exact fun hm => (hy hm).elim
  filter_upwards [havoid] with y hy
  exact (hK (a y).val).2.2 x (hy (a y) (ha y))

theorem primitive_difference_near (hl : HasLocalContractions X)
    {U V : Set X} (hoU : IsOpen U) (hoV : IsOpen V)
    {w v : X → PathQuotient X} (hw : IsPathPrimitive U w)
    (hv : IsPathPrimitive V v) (x : X) (hx : x ∈ U) (hx' : x ∈ V) :
    ∀ᶠ y in 𝓝 x, w y - v y = w x - v x := by
  obtain ⟨W, hoW, hxW, H, h0, h1, hH⟩ :=
    hl x (U ∩ V) (hoU.inter hoV) ⟨hx, hx'⟩
  filter_upwards [hoW.mem_nhds hxW] with y hy
  let a : W := ⟨y, hy⟩
  let p : C(I, X) := ⟨fun t => H (t, a), by fun_prop⟩
  have e0 : p 0 = x := h0 a
  have e1 : p 1 = y := h1 a
  have he := (hw p (fun t => (hH t a).1)).symm.trans
    (hv p (fun t => (hH t a).2))
  rw [e0, e1] at he
  exact exchange_sub he

/-- A finite closed cover suffices for the incidence comparison. Each
region lies in a larger open set with a singular path primitive. Edge
representatives need only be locally constant relative to the closed
pairwise intersections. The resulting open cover has the same relations. -/
theorem integralH1_torsionFree_of_closed_incidence
    [CompactSpace X] [T2Space X] (hloc : HasLocalContractions X)
    {ι : Type w} [Finite ι] {E : Type r} {F : Type s} (pos neg : E → F)
    (K V : ι → Set X) (hK : ∀ i, IsClosed (K i))
    (hc : ∀ x : X, ∃ i, x ∈ K i) (ho : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i)
    (w : ι → X → PathQuotient X)
    (hw : ∀ i, IsPathPrimitive (V i) (w i))
    (R : (E → ℤ) →+ PathQuotient X) (d : ι → ι → X → E → ℤ)
    (hl : ∀ i j x, x ∈ K i → x ∈ K j →
      ∀ᶠ y in 𝓝 x, y ∈ K i → y ∈ K j → d i j y = d i j x)
    (hd : ∀ i j x, x ∈ K i → x ∈ K j →
      R (d i j x) = w i x - w j x)
    (hrel : transitionRelations K d = (faceIncidence pos neg).range)
    (n : ℤ) (hn : n ≠ 0) (z : IntegralH1 X) (hz : n • z = 0) : z = 0 := by
  classical
  let P (x y : X) := ∀ i j : ι, y ∈ K i → y ∈ K j → d i j y = d i j x
  have hP (x : X) : ∀ᶠ y in 𝓝 x, P x y := by
    unfold P
    refine Filter.eventually_all.mpr ?_
    intro i
    refine Filter.eventually_all.mpr ?_
    intro j
    by_cases h : x ∈ K i ∩ K j
    · exact hl i j x h.1 h.2
    · filter_upwards [((hK i).inter (hK j)).isOpen_compl.mem_nhds h] with y hy
      exact fun hi hj => (hy ⟨hi, hj⟩).elim
  obtain ⟨r, _, hr⟩ := compact_neighborhood_choice P hP
  let g (i j : ι) (y : X) := d i j (r y)
  have hg (i j : ι) (x : X) (hi : x ∈ K i) (hj : x ∈ K j) :
      ∀ᶠ y in 𝓝 x, g i j y = d i j x := by
    filter_upwards [hr x] with y hy
    exact (hy i j hi hj).symm
  let B (x y : X) := (∀ i : ι, y ∈ K i → x ∈ K i) ∧
    ∀ i j : ι, x ∈ K i → x ∈ K j →
      y ∈ V i ∧ g i j y = d i j x ∧ R (g i j y) = w i y - w j y
  have hB (x : X) : ∀ᶠ y in 𝓝 x, B x y := by
    have hleft : ∀ᶠ y in 𝓝 x, ∀ i : ι, y ∈ K i → x ∈ K i := by
      refine Filter.eventually_all.mpr ?_
      intro i
      by_cases hi : x ∈ K i
      · exact Filter.Eventually.of_forall fun _ _ => hi
      · filter_upwards [(hK i).isOpen_compl.mem_nhds hi] with y hy
        exact fun hm => (hy hm).elim
    have hright : ∀ᶠ y in 𝓝 x, ∀ i j : ι, x ∈ K i → x ∈ K j →
        y ∈ V i ∧ g i j y = d i j x ∧ R (g i j y) = w i y - w j y := by
      refine Filter.eventually_all.mpr ?_
      intro i
      refine Filter.eventually_all.mpr ?_
      intro j
      by_cases h : x ∈ K i ∩ K j
      · have hdiff := primitive_difference_near hloc (ho i) (ho j) (hw i) (hw j)
          x (hKV i h.1) (hKV j h.2)
        filter_upwards [(ho i).mem_nhds (hKV i h.1), hg i j x h.1 h.2,
          hdiff] with y hy he hdiff'
        intro _ _
        refine ⟨hy, he, ?_⟩
        rw [he, hd i j x h.1 h.2, hdiff']
      · exact Filter.Eventually.of_forall fun _ hi hj => (h ⟨hi, hj⟩).elim
    exact hleft.and hright
  let W (x : X) := interior {y : X | B x y}
  have hW (x : X) : ∀ᶠ y in 𝓝 x, y ∈ W x := by
    have hx : x ∈ W x := mem_interior_iff_mem_nhds.mpr (hB x)
    exact isOpen_interior.mem_nhds hx
  obtain ⟨s, hs, hs'⟩ := compact_neighborhood_choice (fun x y => y ∈ W x) hW
  let U (i : ι) := interior {y : X | s y ∈ K i}
  have hKU (i : ι) : K i ⊆ U i := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hs' x] with y hy
    have hb : B (s y) x := interior_subset hy
    exact hb.1 i hx
  have hmem (i : ι) (x : X) (hx : x ∈ U i) : s x ∈ K i := by
    exact (interior_subset : interior {y : X | s y ∈ K i} ⊆
      {y : X | s y ∈ K i}) hx
  have hb (x : X) : B (s x) x := interior_subset (hs x)
  have hUV (i : ι) : U i ⊆ V i := by
    intro x hx
    exact ((hb x).2 i i (hmem i x hx) (hmem i x hx)).1
  have hcover (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨i, hi⟩ := hc x
    exact ⟨i, hKU i hi⟩
  have hprim (i : ι) : IsPathPrimitive (U i) (w i) := by
    intro p hp
    exact hw i p (fun t => hUV i (hp t))
  have glocal (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      ∀ᶠ y in 𝓝 x, g i j y = g i j x := by
    have hi' := hmem i x hi
    have hj' := hmem j x hj
    filter_upwards [isOpen_interior.mem_nhds (hs x)] with y hy
    have hy' : B (s x) y := interior_subset hy
    exact ((hy'.2 i j hi' hj').2.1).trans ((hb x).2 i j hi' hj').2.1.symm
  have gproj (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      R (g i j x) = w i x - w j x :=
    ((hb x).2 i j (hmem i x hi) (hmem j x hj)).2.2
  have grel : transitionRelations U g = transitionRelations K d := by
    unfold transitionRelations
    apply congrArg (fun T : Set (E → ℤ) => AddSubgroup.closure T)
    ext a
    constructor
    · rintro ⟨i, j, k, x, hi, hj, hk, he⟩
      have hi' := hmem i x hi
      have hj' := hmem j x hj
      have hk' := hmem k x hk
      refine ⟨i, j, k, s x, hi', hj', hk', ?_⟩
      rw [((hb x).2 i j hi' hj').2.1, ((hb x).2 j k hj' hk').2.1,
        ((hb x).2 i k hi' hk').2.1] at he
      exact he
    · rintro ⟨i, j, k, x, hi, hj, hk, he⟩
      refine ⟨i, j, k, x, hKU i hi, hKU j hj, hKU k hk, ?_⟩
      rw [(hg i j x hi hj).self_of_nhds, (hg j k x hj hk).self_of_nhds,
        (hg i k x hi hk).self_of_nhds]
      exact he
  exact integralH1_torsionFree_of_incidence pos neg U (fun _ => isOpen_interior)
    hcover w hprim R g glocal gproj (grel.trans hrel) n hn z hz

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology unitInterval

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The closed coordinate disk, with the source restriction made explicit. -/
def chartDisk (x : X) (r : ℝ) : Set X :=
  {y | y ∈ (chartAt ℂ x).source ∧
    dist (chartAt ℂ x y) (chartAt ℂ x x) ≤ r}

/-- The coordinate circle bounding a disk. -/
def chartCircle (x : X) (r : ℝ) : Set X :=
  {y | y ∈ (chartAt ℂ x).source ∧
    dist (chartAt ℂ x y) (chartAt ℂ x x) = r}

theorem chartDisk_mem_interior (x y : X) (r : ℝ)
    (hy : y ∈ (chartAt ℂ x).source)
    (hd : dist (chartAt ℂ x y) (chartAt ℂ x x) < r) :
    y ∈ interior (chartDisk x r) := by
  let e := chartAt ℂ x
  have he : ContinuousAt e y :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hy)
  have hb : e y ∈ Metric.ball (e x) r := Metric.mem_ball.mpr hd
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [e.open_source.mem_nhds hy,
    he.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hb)] with z hz hz'
  exact ⟨hz, (Metric.mem_ball.mp hz').le⟩

theorem chartDisk_isClosed [T2Space X] (x : X) (r : ℝ)
    (hr : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    IsClosed (chartDisk x r) := by
  let e := chartAt ℂ x
  have he : chartDisk x r = e.symm '' Metric.closedBall (e x) r := by
    ext y
    constructor
    · intro hy
      exact ⟨e y, Metric.mem_closedBall.mpr hy.2, e.left_inv hy.1⟩
    · rintro ⟨z, hz, rfl⟩
      have ht : z ∈ e.target := hr hz
      refine ⟨e.map_target ht, ?_⟩
      change dist (e (e.symm z)) (e x) ≤ r
      rw [e.right_inv ht]
      exact Metric.mem_closedBall.mp hz
  rw [he]
  exact ((isCompact_closedBall (e x) r).image_of_continuousOn
    (e.symm.continuousOn.mono hr)).isClosed

/-- The part of a disk left after removing the open interiors of all
preceding disks. The order is only used to choose the regions. -/
def diskRegion {m : ℕ} (c : Fin m → X) (r : Fin m → ℝ) (i : Fin m) : Set X :=
  chartDisk (c i) (r i) ∩
    (⋃ j : {j : Fin m // j < i}, interior (chartDisk (c j.val) (r j.val)))ᶜ

theorem diskRegion_isClosed [T2Space X] {m : ℕ} (c : Fin m → X)
    (r : Fin m → ℝ) (i : Fin m)
    (hr : Metric.closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆
      (chartAt ℂ (c i)).target) : IsClosed (diskRegion c r i) := by
  exact (chartDisk_isClosed (c i) (r i) hr).inter
    (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl

theorem diskRegion_cover {m : ℕ} (c : Fin m → X) (r : Fin m → ℝ)
    (hc : ∀ x : X, ∃ i, x ∈ chartDisk (c i) (r i)) :
    ∀ x : X, ∃ i, x ∈ diskRegion c r i := by
  classical
  intro x
  let s := Finset.univ.filter (fun i : Fin m => x ∈ chartDisk (c i) (r i))
  have hmem (i : Fin m) : i ∈ s ↔ x ∈ chartDisk (c i) (r i) := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨k, hk⟩ := hc x
  have hs : s.Nonempty := ⟨k, (hmem k).mpr hk⟩
  let i := s.min' hs
  refine ⟨i, (hmem i).mp (s.min'_mem hs), ?_⟩
  intro hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  have hji : i ≤ j.val := s.min'_le j.val
    ((hmem j.val).mpr (interior_subset hj))
  exact (not_le.mpr j.property) hji

theorem diskRegion_overlap_circle {m : ℕ} {c : Fin m → X} {r : Fin m → ℝ}
    {i j : Fin m} (hij : i < j) {x : X}
    (hi : x ∈ diskRegion c r i) (hj : x ∈ diskRegion c r j) :
    x ∈ chartCircle (c i) (r i) := by
  refine ⟨hi.1.1, le_antisymm hi.1.2 ?_⟩
  by_contra h
  have hx := chartDisk_mem_interior (c i) x (r i) hi.1.1 (lt_of_not_ge h)
  exact hj.2 (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hx⟩)

/-- A compact curve admits a finite family of coordinate disks with an
independent nonempty interval of admissible radii at each center. Even the
smallest disks cover, and the largest disks lie in open sets carrying
singular path primitives. The empty curve allows an empty family. -/
theorem exists_chartDisk_cover [CompactSpace X] :
    ∃ (m : ℕ) (c : Fin m → X) (a b : Fin m → ℝ)
      (V : Fin m → Set X) (w : Fin m → X → PathQuotient X),
      (∀ i, 0 < a i ∧ a i < b i ∧
        Metric.closedBall (chartAt ℂ (c i) (c i)) (b i) ⊆
          (chartAt ℂ (c i)).target ∧
        IsOpen (V i) ∧ chartDisk (c i) (b i) ⊆ V i ∧
        IsPathPrimitive (V i) (w i)) ∧
      ∀ y : X, ∃ i, y ∈ interior (chartDisk (c i) (a i)) := by
  classical
  have hlocal (x : X) : ∃ (a b : ℝ) (V : Set X) (w : X → PathQuotient X),
      0 < a ∧ a < b ∧
      Metric.closedBall (chartAt ℂ x x) b ⊆ (chartAt ℂ x).target ∧
      IsOpen V ∧ chartDisk x b ⊆ V ∧ IsPathPrimitive V w := by
    obtain ⟨V, ho, hx, H, h0, h1, _⟩ :=
      chartedSpace_hasLocalContractions (X := X) x Set.univ isOpen_univ
        (Set.mem_univ x)
    obtain ⟨w, hw⟩ := primitive_of_contraction H
      (fun y z => (h0 y).trans (h0 z).symm) h1
    let e := chartAt ℂ x
    have hs : x ∈ e.source := mem_chart_source ℂ x
    have ht : e x ∈ e.target := e.map_source hs
    have he : ContinuousAt e.symm (e x) :=
      e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)
    have hv : e.symm ⁻¹' V ∈ 𝓝 (e x) := by
      apply he.preimage_mem_nhds
      apply ho.mem_nhds
      rw [e.left_inv hs]
      exact hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (e.open_target.mem_nhds ht) hv)
    let b := r / 2
    have hb : 0 < b := half_pos hr
    have hsub : Metric.closedBall (e x) b ⊆ e.target ∩ e.symm ⁻¹' V := by
      intro z hz
      exact hball (Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr)))
    refine ⟨b / 2, b, V, w, half_pos hb, half_lt_self hb,
      fun _ hz => (hsub hz).1, ho, ?_, hw⟩
    intro y hy
    have hym : e y ∈ Metric.closedBall (e x) b := Metric.mem_closedBall.mpr hy.2
    have hyv : e.symm (e y) ∈ V := (hsub hym).2
    rw [e.left_inv hy.1] at hyv
    exact hyv
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hlocal
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice ha
  obtain ⟨V, hV⟩ := Classical.axiomOfChoice hb
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice hV
  let U (x : X) := interior (chartDisk x (a x))
  have hc : (Set.univ : Set X) ⊆ ⋃ x : X, U x := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, chartDisk_mem_interior x x (a x)
      (mem_chart_source ℂ x) ?_⟩
    rw [dist_self]
    exact (hw x).1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_interior) hc
  let e := (Fintype.equivFin ↥s).symm
  let c : Fin (Fintype.card ↥s) → X := fun i => (e i).val
  refine ⟨Fintype.card ↥s, c, fun i => a (c i), fun i => b (c i),
    fun i => V (c i), fun i => w (c i), fun i => hw (c i), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
  obtain ⟨hxs, hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hxs⟩
  refine ⟨i, ?_⟩
  have hci : c i = x := congrArg (fun z : ↥s => z.val) hi
  change y ∈ U (c i)
  rw [hci]
  exact hy

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

def circleSide (x p z : X) : ℝ :=
  ((chartAt ℂ x z - chartAt ℂ x x) / (chartAt ℂ x p - chartAt ℂ x x)).im

def circleCrossingSide (x : X) (r : ℝ) (y : X) (s : ℝ)
    (p : X) (σ : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 p, z ∈ chartCircle x r → z ≠ p →
    (0 < σ * circleSide x p z ∧ dist (chartAt ℂ y z) (chartAt ℂ y y) < s) ∨
    (σ * circleSide x p z < 0 ∧ s < dist (chartAt ℂ y z) (chartAt ℂ y y))

/-- Opposite local intersection signs in the two complex coordinates. -/
def OrientedCircleCrossings (x : X) (r : ℝ) (y : X) (s : ℝ) : Prop :=
  ∀ p : X, p ∈ chartCircle x r → p ∈ chartCircle y s →
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      circleCrossingSide x r y s p σ ∧ circleCrossingSide y s x r p (-σ)

theorem chartCircle_isCompact (x : X) (r : ℝ)
    (hr : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    IsCompact (chartCircle x r) := by
  let e := chartAt ℂ x
  have ht : Metric.sphere (e x) r ⊆ e.target := by
    intro z hz
    exact hr (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hz).le)
  have he : chartCircle x r = e.symm '' Metric.sphere (e x) r := by
    ext p
    constructor
    · intro hp
      exact ⟨e p, Metric.mem_sphere.mpr hp.2, e.left_inv hp.1⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_target (ht hz), ?_⟩
      change dist (e (e.symm z)) (e x) = r
      rw [e.right_inv (ht hz)]
      exact Metric.mem_sphere.mp hz
  rw [he]
  exact (isCompact_sphere (e x) r).image_of_continuousOn
    (e.symm.continuousOn.mono ht)

theorem finite_circle_crossings [T2Space X] {x y : X} {r s : ℝ}
    (hr : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    (hs : Metric.closedBall (chartAt ℂ y y) s ⊆ (chartAt ℂ y).target)
    (h : OrientedCircleCrossings x r y s) :
    (chartCircle x r ∩ chartCircle y s).Finite := by
  let K := chartCircle x r ∩ chartCircle y s
  have hK : IsCompact K := (chartCircle_isCompact x r hr).inter_right
    (chartCircle_isCompact y s hs).isClosed
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hloc (p : ↥K) : ∀ᶠ z in 𝓝 p.val, z ∈ K → z = p.val := by
    obtain ⟨σ, _, hside, _⟩ := h p.val p.property.1 p.property.2
    filter_upwards [hside] with z hz
    intro hk
    by_contra hne
    rcases hz hk.1 hne with hlt | hgt
    · exact (ne_of_lt hlt.2) hk.2.2
    · exact (ne_of_gt hgt.2) hk.2.2
  have hf : ((fun p : ↥K => p.val) '' (Set.univ : Set ↥K)).Finite := by
    apply finite_image_of_local_eq _ isCompact_univ
    intro p
    let V : Set ↥K := {z | z.val = p.val.val}
    have hv : V ∈ 𝓝 p.val := by
      have hc : ContinuousAt (fun z : ↥K => z.val) p.val :=
        continuous_subtype_val.continuousAt
      filter_upwards [Filter.Tendsto.eventually hc (hloc p.val)] with z hz
      exact hz z.property
    refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hv, ?_⟩
    intro z hz
    exact (interior_subset : interior V ⊆ V) hz
  apply hf.subset
  intro z hz
  exact ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩

/-- Given countability of exceptional levels on each earlier circle,
choose all radii in their original open intervals. The resulting circles
cross with opposite signs and no three have a common point. -/
theorem exists_general_position_radii [T2Space X] {m : ℕ}
    (c : Fin m → X) (a b : Fin m → ℝ)
    (hab : ∀ i, a i < b i)
    (ht : ∀ i, Metric.closedBall (chartAt ℂ (c i) (c i)) (b i) ⊆
      (chartAt ℂ (c i)).target)
    (hbad : ∀ i j : Fin m, i < j → ∀ t ∈ Set.Ioo (a i) (b i),
      {s : ℝ | s ∈ Set.Ioo (a j) (b j) ∧
        ¬ OrientedCircleCrossings (c i) t (c j) s}.Countable) :
    ∃ r : Fin m → ℝ, (∀ i, r i ∈ Set.Ioo (a i) (b i)) ∧
      (∀ i j, i < j → OrientedCircleCrossings (c i) (r i) (c j) (r j)) ∧
      ∀ i j k, i < j → j < k → ∀ p : X,
        p ∈ chartCircle (c i) (r i) → p ∈ chartCircle (c j) (r j) →
        p ∉ chartCircle (c k) (r k) := by
  classical
  have aux (n : ℕ) (hn : n ≤ m) :
      ∃ r : Fin m → ℝ,
        (∀ i, i.val < n → r i ∈ Set.Ioo (a i) (b i)) ∧
        (∀ i j, i < j → j.val < n →
          OrientedCircleCrossings (c i) (r i) (c j) (r j)) ∧
        ∀ i j k, i < j → j < k → k.val < n → ∀ p : X,
          p ∈ chartCircle (c i) (r i) → p ∈ chartCircle (c j) (r j) →
          p ∉ chartCircle (c k) (r k) := by
    induction n with
    | zero =>
      refine ⟨a, ?_, ?_, ?_⟩
      · intro i hi
        exact (Nat.not_lt_zero _ hi).elim
      · intro i j _ hj
        exact (Nat.not_lt_zero _ hj).elim
      · intro i j k _ _ hk
        exact (Nat.not_lt_zero _ hk).elim
    | succ n ih =>
      obtain ⟨r, hr, hp, htr⟩ := ih (Nat.le_of_succ_le hn)
      let k : Fin m := ⟨n, hn⟩
      let B : Set ℝ := ⋃ i : {i : Fin m // i < k},
        {s : ℝ | s ∈ Set.Ioo (a k) (b k) ∧
          ¬ OrientedCircleCrossings (c i.val) (r i.val) (c k) s}
      have hB : B.Countable := by
        apply Set.countable_iUnion
        intro i
        exact hbad i.val k i.property (r i.val) (hr i.val i.property)
      let J := {d : Fin m × Fin m // d.1 < d.2 ∧ d.2 < k}
      let D (p : X) := dist (chartAt ℂ (c k) p) (chartAt ℂ (c k) (c k))
      let T : Set ℝ := ⋃ d : J, D ''
        (chartCircle (c d.val.1) (r d.val.1) ∩
          chartCircle (c d.val.2) (r d.val.2))
      have htarget (i : Fin m) (hi : i < k) :
          Metric.closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆
            (chartAt ℂ (c i)).target := by
        intro z hz
        exact ht i (Metric.mem_closedBall.mpr
          (le_trans (Metric.mem_closedBall.mp hz) (hr i hi).2.le))
      have hT : T.Finite := by
        apply Set.finite_iUnion
        intro d
        have hij := d.property.1
        have hjk := d.property.2
        exact (finite_circle_crossings (htarget _ (lt_trans hij hjk))
          (htarget _ hjk) (hp _ _ hij hjk)).image D
      have hchoose : ∃ s ∈ Set.Ioo (a k) (b k), s ∉ B ∪ T := by
        by_contra h
        have hsub : Set.Ioo (a k) (b k) ⊆ B ∪ T := by
          intro s hs
          by_contra hn
          exact h ⟨s, hs, hn⟩
        have hcount := (hB.union hT.countable).mono hsub
        have hz : MeasureTheory.volume (Set.Ioo (a k) (b k)) = 0 := by
          apply Set.Countable.measure_zero
          exact hcount
        rw [Real.volume_Ioo] at hz
        exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab k)))) hz
      obtain ⟨s, hs, havoid⟩ := hchoose
      let r' := Function.update r k s
      have hnew : r' k = s := Function.update_self _ _ _
      have hold (i : Fin m) (hi : i < k) : r' i = r i :=
        Function.update_of_ne (ne_of_lt hi) _ _
      refine ⟨r', ?_, ?_, ?_⟩
      · intro i hi
        have hik : i ≤ k := Nat.le_of_lt_succ hi
        rcases lt_or_eq_of_le hik with hil | rfl
        · rw [hold i hil]
          exact hr i hil
        · rw [hnew]
          exact hs
      · intro i j hij hj
        have hjk : j ≤ k := Nat.le_of_lt_succ hj
        have hik := lt_of_lt_of_le hij hjk
        rw [hold i hik]
        rcases lt_or_eq_of_le hjk with hjl | hjl
        · rw [hold j hjl]
          exact hp i j hij hjl
        · subst j
          rw [hnew]
          by_contra hfail
          exact havoid (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hik⟩, hs, hfail⟩))
      · intro i j l hij hjl hl p
        have hlk : l ≤ k := Nat.le_of_lt_succ hl
        have hjk := lt_of_lt_of_le hjl hlk
        have hik := lt_trans hij hjk
        rw [hold i hik, hold j hjk]
        rcases lt_or_eq_of_le hlk with hlt | heq
        · rw [hold l hlt]
          exact htr i j l hij hjl hlt p
        · subst l
          rw [hnew]
          intro hi hj hk
          have hd : D p = s := hk.2
          exact havoid (Or.inr (Set.mem_iUnion.mpr
            ⟨⟨(i, j), hij, hjk⟩, p, ⟨hi, hj⟩, hd⟩))
  obtain ⟨r, hr, hp, htr⟩ := aux m le_rfl
  exact ⟨r, fun i => hr i i.isLt, fun i j hij => hp i j hij j.isLt,
    fun i j k hij hjk => htr i j k hij hjk k.isLt⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

def circleRatio (x p z : X) : ℂ :=
  (chartAt ℂ x z - chartAt ℂ x x) / (chartAt ℂ x p - chartAt ℂ x x)

private theorem circleRatio_denom {x p : X} {r : ℝ}
    (hr : 0 < r) (hp : p ∈ chartCircle x r) :
    chartAt ℂ x p - chartAt ℂ x x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [← dist_eq_norm, hp.2]
  exact hr

theorem circleRatio_self {x p : X} {r : ℝ}
    (hr : 0 < r) (hp : p ∈ chartCircle x r) : circleRatio x p p = 1 :=
  div_self (circleRatio_denom hr hp)

theorem circleRatio_norm {x p : X} {r : ℝ}
    (hp : p ∈ chartCircle x r) (z : X) :
    ‖circleRatio x p z‖ = dist (chartAt ℂ x z) (chartAt ℂ x x) / r := by
  unfold circleRatio
  rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, hp.2]

theorem circleRatio_continuousAt {x p : X} {r : ℝ}
    (hr : 0 < r) (hp : p ∈ chartCircle x r) :
    ContinuousAt (circleRatio x p) p := by
  have he : ContinuousAt (chartAt ℂ x) p :=
    (chartAt ℂ x).continuousOn.continuousAt
      ((chartAt ℂ x).open_source.mem_nhds hp.1)
  exact (he.sub continuousAt_const).div continuousAt_const
    (circleRatio_denom hr hp)

private theorem circleRatio_ne_one {x p z : X} {r : ℝ}
    (hr : 0 < r) (hp : p ∈ chartCircle x r)
    (hz : z ∈ chartCircle x r) (hne : z ≠ p) : circleRatio x p z ≠ 1 := by
  intro h
  have he := (div_eq_iff (circleRatio_denom hr hp)).mp h
  rw [one_mul] at he
  apply hne
  apply (chartAt ℂ x).injOn hz.1 hp.1
  exact sub_left_inj.mp he

private def crossingFactor (u v d : ℂ) : ℝ :=
  (u.re + 1) * (d.im * (v.re + 1) - d.re * v.im) +
    u.im * (d.re * (v.re + 1) + d.im * v.im)

private theorem crossingFactor_self (d : ℂ) :
    crossingFactor 1 1 d = 4 * d.im := by
  simp only [crossingFactor, Complex.one_re, Complex.one_im]
  ring

private theorem crossingFactor_identity {u v d : ℂ}
    (hu : ‖u‖ = 1) (he : v - 1 = d * (u - 1)) :
    (‖v‖ ^ 2 - 1) * (u.re + 1) = -(crossingFactor u v d * u.im) := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, sub_zero] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold crossingFactor
  linear_combination
    (v.re + 1) * (u.re + 1) * hre +
    v.im * (u.re + 1) * him +
    (d.re * (v.re + 1) + d.im * v.im) * hu'

private theorem crossingFactor_sign {u v d : ℂ} {σ : ℝ}
    (hu : ‖u‖ = 1) (hne : u ≠ 1) (ha : 0 < u.re + 1)
    (he : v - 1 = d * (u - 1)) (hσ : σ = 1 ∨ σ = -1)
    (hk : 0 < σ * crossingFactor u v d) :
    (0 < σ * u.im ∧ ‖v‖ < 1) ∨ (σ * u.im < 0 ∧ 1 < ‖v‖) := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
  have him : u.im ≠ 0 := by
    intro hi
    have heq : (u.re - 1) * (u.re + 1) = 0 := by
      rw [hi] at hu'
      nlinarith
    have hre := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right ha.ne')
    apply hne
    apply Complex.ext
    · simpa only [Complex.one_re] using hre
    · simpa only [Complex.one_im] using hi
  have hσ0 : σ ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp
  have hprod : (σ * crossingFactor u v d) * (σ * u.im) =
      crossingFactor u v d * u.im := by
    rcases hσ with rfl | rfl <;> ring
  have hid := crossingFactor_identity hu he
  rw [← hprod] at hid
  rcases lt_or_gt_of_ne (mul_ne_zero hσ0 him) with hneg | hpos
  · right
    refine ⟨hneg, ?_⟩
    have ht : 0 < (‖v‖ ^ 2 - 1) * (u.re + 1) := by
      rw [hid]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hk hneg)
    by_contra h
    have hs : ‖v‖ ^ 2 - 1 ≤ 0 := by
      nlinarith [norm_nonneg v, le_of_not_gt h]
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hs ha.le)) ht
  · left
    refine ⟨hpos, ?_⟩
    have ht : (‖v‖ ^ 2 - 1) * (u.re + 1) < 0 := by
      rw [hid]
      exact neg_neg_of_pos (mul_pos hk hpos)
    by_contra h
    have hs : 0 ≤ ‖v‖ ^ 2 - 1 := by
      nlinarith [le_of_not_gt h]
    exact (not_lt_of_ge (mul_nonneg hs ha.le)) ht

theorem circleCrossingSide_of_secant {x y p : X} {r s σ : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hx : p ∈ chartCircle x r) (hy : p ∈ chartCircle y s)
    (d : X → ℂ) (hd : ContinuousAt d p)
    (he : ∀ᶠ z in 𝓝 p, circleRatio y p z - 1 =
      d z * (circleRatio x p z - 1))
    (hσ : σ = 1 ∨ σ = -1) (hsgn : 0 < σ * (d p).im) :
    circleCrossingSide x r y s p σ := by
  have hu := circleRatio_continuousAt hr hx
  have hv := circleRatio_continuousAt hs hy
  have hu1 := circleRatio_self hr hx
  have hv1 := circleRatio_self hs hy
  have hc : ContinuousAt (fun z => σ * crossingFactor
      (circleRatio x p z) (circleRatio y p z) (d z)) p := by
    unfold crossingFactor
    fun_prop
  have hcp : 0 < σ * crossingFactor (circleRatio x p p)
      (circleRatio y p p) (d p) := by
    rw [hu1, hv1, crossingFactor_self]
    nlinarith
  have ha : ContinuousAt (fun z => (circleRatio x p z).re + 1) p := by
    fun_prop
  have hap : 0 < (circleRatio x p p).re + 1 := by
    rw [hu1, Complex.one_re]
    exact add_pos one_pos one_pos
  unfold circleCrossingSide
  filter_upwards [he, hc.preimage_mem_nhds (Ioi_mem_nhds hcp),
    ha.preimage_mem_nhds (Ioi_mem_nhds hap)] with z hz hk haz
  intro hzx hne
  have hunit : ‖circleRatio x p z‖ = 1 := by
    rw [circleRatio_norm hx, hzx.2, div_self hr.ne']
  have hsign := crossingFactor_sign hunit
    (circleRatio_ne_one hr hx hzx hne) haz hz hσ hk
  rw [circleRatio_norm hy, div_lt_one hs, one_lt_div hs] at hsign
  exact hsign

private theorem inverse_secant_sign {d : ℂ} {σ : ℝ}
    (hd : d ≠ 0) (h : 0 < σ * d.im) : 0 < -σ * (d⁻¹).im := by
  have he := mul_inv_cancel₀ hd
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im] at hre him
  have hprod : (-σ * (d⁻¹).im) * (d.re ^ 2 + d.im ^ 2) = σ * d.im := by
    linear_combination (σ * d.im) * hre - (σ * d.re) * him
  have hp : 0 < (-σ * (d⁻¹).im) * (d.re ^ 2 + d.im ^ 2) := by
    rw [hprod]
    exact h
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))) hp

theorem orientedCrossing_of_secant {x y p : X} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hx : p ∈ chartCircle x r) (hy : p ∈ chartCircle y s)
    (d : X → ℂ) (hd : ContinuousAt d p)
    (he : ∀ᶠ z in 𝓝 p, circleRatio y p z - 1 =
      d z * (circleRatio x p z - 1)) (hne : (d p).im ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      circleCrossingSide x r y s p σ ∧ circleCrossingSide y s x r p (-σ) := by
  have hd0 : d p ≠ 0 := by
    intro h
    apply hne
    rw [h, Complex.zero_im]
  have hchoose : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (d p).im := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul] using neg_pos.mpr hn⟩
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact hp⟩
  obtain ⟨σ, hσ, hsgn⟩ := hchoose
  refine ⟨σ, hσ, circleCrossingSide_of_secant hr hs hx hy d hd he hσ hsgn, ?_⟩
  have hi : ContinuousAt (fun z => (d z)⁻¹) p := hd.inv₀ hd0
  have hnear : ∀ᶠ z in 𝓝 p, d z ≠ 0 := by
    exact hd.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds
      (show d p ∈ ({0} : Set ℂ)ᶜ from hd0))
  have hei : ∀ᶠ z in 𝓝 p, circleRatio x p z - 1 =
      (d z)⁻¹ * (circleRatio y p z - 1) := by
    filter_upwards [he, hnear] with z hz hn
    rw [hz, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hσ' : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  exact circleCrossingSide_of_secant hs hr hy hx (fun z => (d z)⁻¹)
    hi hei hσ' (inverse_secant_sign hd0 hsgn)

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

private theorem countable_image_of_local_eq_real {B : Type*}
    (f : ℝ → B) (S : Set ℝ)
    (h : ∀ t ∈ S, ∀ᶠ u in 𝓝 t, u ∈ S → f u = f t) :
    (f '' S).Countable := by
  classical
  let J := {q : ℚ × ℚ // ∃ x ∈ S, (q.1 : ℝ) < x ∧ x < (q.2 : ℝ)}
  let point : J → ℝ := fun q => Classical.choose q.property
  apply (Set.countable_range (fun q : J => f (point q))).mono
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (show {u : ℝ | u ∈ S → f u = f t} ∈ 𝓝 t from h t ht)
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn (sub_lt_self t hr)
  obtain ⟨b, htb, hb⟩ := exists_rat_btwn (lt_add_of_pos_right t hr)
  let q : J := ⟨(a, b), t, ht, hat, htb⟩
  have hp : point q ∈ S ∧ (a : ℝ) < point q ∧ point q < (b : ℝ) :=
    Classical.choose_spec q.property
  refine ⟨q, ?_⟩
  have hm : point q ∈ Metric.ball t r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2]
  exact hball hm hp.1

theorem countable_analytic_critical_values (f : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hf : AnalyticOnNhd ℝ f U) :
    (f '' {t | t ∈ U ∧ deriv f t = 0}).Countable := by
  apply countable_image_of_local_eq_real
  intro t ht
  rcases (hf t ht.1).deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (ho.mem_nhds ht.1)
        (show {u : ℝ | deriv f u = 0} ∈ 𝓝 t from hzero))
    have same (a b : ℝ) (hab : a < b)
        (ha : a ∈ Metric.ball t r) (hb : b ∈ Metric.ball t r) :
        f b = f a := by
      have hsub : Set.Icc a b ⊆ Metric.ball t r := by
        intro x hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
        exact ⟨lt_of_lt_of_le ha.1 (sub_le_sub hx.1 le_rfl),
          lt_of_le_of_lt (sub_le_sub hx.2 le_rfl) hb.2⟩
      have hdiff : DifferentiableOn ℝ f (Set.Icc a b) := by
        intro x hx
        exact (hf x (hball (hsub hx)).1).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hab hdiff.continuousOn
        (hdiff.mono Set.Ioo_subset_Icc_self)
      have hz : deriv f c = 0 := (hball (hsub ⟨hc.1.le, hc.2.le⟩)).2
      rw [hz] at he
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
        (sub_ne_zero.mpr hab.ne'))
    filter_upwards [Metric.ball_mem_nhds t hr] with u hu
    intro _
    rcases lt_trichotomy u t with hut | hut | htu
    · exact (same u t hut hu (Metric.mem_ball_self hr)).symm
    · rw [hut]
    · exact same t u htu (Metric.mem_ball_self hr) hu
  · rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hne] with u hu
    intro hus
    by_cases hut : u = t
    · rw [hut]
    · exact (hu hut hus.2).elim

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

private theorem exists_continuous_secant {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {a : 𝕜} (hf : DifferentiableAt 𝕜 f a) :
    ∃ D : 𝕜 → 𝕜, ContinuousAt D a ∧ ∀ z, f z - f a = D z * (z - a) := by
  classical
  let D : 𝕜 → 𝕜 := fun z => if z = a then deriv f a else slope f a z
  have hlim : Tendsto (slope f a) (𝓝[≠] a) (𝓝 (deriv f a)) :=
    hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have he : D a = deriv f a := ite_eq_left rfl
  refine ⟨D, ?_, ?_⟩
  · change Tendsto D (𝓝 a) (𝓝 (D a))
    rw [he]
    apply tendsto_def.mpr
    intro S hS
    have h : ∀ᶠ z in 𝓝[≠] a, slope f a z ∈ S :=
      hlim.eventually (show ∀ᶠ y in 𝓝 (deriv f a), y ∈ S from hS)
    rw [eventually_nhdsWithin_iff] at h
    change ∀ᶠ z in 𝓝 a, D z ∈ S
    filter_upwards [h] with z hz
    by_cases hza : z = a
    · rw [hza, he]
      exact mem_of_mem_nhds hS
    · unfold D
      rw [ite_eq_right hza]
      exact hz hza
  · intro z
    by_cases hz : z = a
    · subst z
      rw [sub_self, sub_self, mul_zero]
    · unfold D
      rw [ite_eq_right hz, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]

theorem exists_circleRatio_secant {x y p : X} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hx : p ∈ chartCircle x r) (hy : p ∈ chartCircle y s)
    (hxy : DifferentiableAt ℂ ((chartAt ℂ y) ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x p)) :
    ∃ d : X → ℂ, ContinuousAt d p ∧ ∀ᶠ z in 𝓝 p,
      circleRatio y p z - 1 = d z * (circleRatio x p z - 1) := by
  let e := chartAt ℂ x
  let f := chartAt ℂ y
  let a := e p - e x
  let b := f p - f y
  have ha : a ≠ 0 := circleRatio_denom hr hx
  have hb : b ≠ 0 := circleRatio_denom hs hy
  obtain ⟨D, hD, hinc⟩ := exists_continuous_secant hxy
  let d : X → ℂ := fun z => D (e z) * a / b
  have he : ContinuousAt e p :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hx.1)
  have hd : ContinuousAt d p :=
    ((hD.comp he).mul continuousAt_const).div continuousAt_const hb
  refine ⟨d, hd, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx.1] with z hz
  have hi := hinc (e z)
  change f (e.symm (e z)) - f (e.symm (e p)) = D (e z) * (e z - e p) at hi
  rw [e.left_inv hz, e.left_inv hx.1] at hi
  have hn (u v : ℂ) (hv : v ≠ 0) : u / v - 1 = (u - v) / v := by
    rw [sub_div, div_self hv]
  have ea : e z - e x - a = e z - e p := by unfold a; abel
  have eb : f z - f y - b = f z - f p := by unfold b; abel
  change (f z - f y) / b - 1 = D (e z) * a / b * ((e z - e x) / a - 1)
  rw [hn _ b hb, hn _ a ha, ea, eb, hi, div_mul_div_comm,
    mul_right_comm (D (e z)) a (e z - e p), mul_div_mul_right _ _ ha]

def chartRadiusSq (y z : X) : ℝ :=
  dist (chartAt ℂ y z) (chartAt ℂ y y) ^ 2

theorem orientedCrossing_of_regular_circleParam {x y p : X} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hx : p ∈ chartCircle x r) (hy : p ∈ chartCircle y s)
    (hxy : DifferentiableAt ℂ ((chartAt ℂ y) ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x p))
    (γ : ℝ → X) (t : ℝ) (hγ : ContinuousAt γ t) (ht : γ t = p)
    (hcircle : ∀ᶠ u in 𝓝 t, γ u ∈ chartCircle x r)
    (hside : DifferentiableAt ℝ (fun u => circleSide x p (γ u)) t)
    (hreg : deriv (fun u => chartRadiusSq y (γ u)) t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      circleCrossingSide x r y s p σ ∧ circleCrossingSide y s x r p (-σ) := by
  obtain ⟨d, hd, he⟩ := exists_circleRatio_secant hr hs hx hy hxy
  apply orientedCrossing_of_secant hr hs hx hy d hd he
  intro hreal
  let U : ℝ → ℂ := fun u => circleRatio x p (γ u)
  let V : ℝ → ℂ := fun u => circleRatio y p (γ u)
  let K : ℝ → ℝ := fun u => crossingFactor (U u) (V u) (d (γ u))
  let g : ℝ → ℝ := fun u => chartRadiusSq y (γ u)
  let h : ℝ → ℝ := fun u => (U u).im
  have hu : ContinuousAt U t := by
    have hc : ContinuousAt (circleRatio x p) (γ t) := by
      rw [ht]
      exact circleRatio_continuousAt hr hx
    exact hc.comp hγ
  have hv : ContinuousAt V t := by
    have hc : ContinuousAt (circleRatio y p) (γ t) := by
      rw [ht]
      exact circleRatio_continuousAt hs hy
    exact hc.comp hγ
  have hdc : ContinuousAt (fun u => d (γ u)) t := by
    have hc : ContinuousAt d (γ t) := by rw [ht]; exact hd
    exact hc.comp hγ
  have hur : ContinuousAt (fun u => (U u).re) t :=
    Complex.continuous_re.continuousAt.comp hu
  have hui : ContinuousAt (fun u => (U u).im) t :=
    Complex.continuous_im.continuousAt.comp hu
  have hvr : ContinuousAt (fun u => (V u).re) t :=
    Complex.continuous_re.continuousAt.comp hv
  have hvi : ContinuousAt (fun u => (V u).im) t :=
    Complex.continuous_im.continuousAt.comp hv
  have hdr : ContinuousAt (fun u => (d (γ u)).re) t :=
    Complex.continuous_re.continuousAt.comp hdc
  have hdi : ContinuousAt (fun u => (d (γ u)).im) t :=
    Complex.continuous_im.continuousAt.comp hdc
  have ha : ContinuousAt (fun u => (U u).re + 1) t :=
    hur.add continuousAt_const
  have hb : ContinuousAt (fun u => (V u).re + 1) t :=
    hvr.add continuousAt_const
  have hk : ContinuousAt K t := by
    unfold K crossingFactor
    exact (ha.mul ((hdi.mul hb).sub (hdr.mul hvi))).add
      (hui.mul ((hdr.mul hb).add (hdi.mul hvi)))
  have hut : U t = 1 := by unfold U; rw [ht, circleRatio_self hr hx]
  have hvt : V t = 1 := by unfold V; rw [ht, circleRatio_self hs hy]
  have hkt : K t = 0 := by
    unfold K
    rw [hut, hvt, ht, crossingFactor_self, hreal, mul_zero]
  have hht : h t = 0 := by unfold h; rw [hut, Complex.one_im]
  have hgt : g t = s ^ 2 := by
    unfold g chartRadiusSq
    rw [ht, hy.2]
  have hg : DifferentiableAt ℝ g t := by
    by_contra hn
    exact hreg (deriv_zero_of_not_differentiableAt hn)
  have hh : DifferentiableAt ℝ h t := hside
  have hg' : Tendsto (slope g t) (𝓝[≠] t) (𝓝 (deriv g t)) :=
    hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  have hh' : Tendsto (slope h t) (𝓝[≠] t) (𝓝 (deriv h t)) :=
    hasDerivAt_iff_tendsto_slope.mp hh.hasDerivAt
  have ha' : Tendsto (fun u => (U u).re + 1) (𝓝[≠] t) (𝓝 ((U t).re + 1)) :=
    ha.continuousWithinAt
  have hk' : Tendsto K (𝓝[≠] t) (𝓝 (K t)) := hk.continuousWithinAt
  have hl : Tendsto (fun u => slope g t u * ((U u).re + 1))
      (𝓝[≠] t) (𝓝 (deriv g t * ((U t).re + 1))) := hg'.mul ha'
  have hr' : Tendsto (fun u => -(K u * slope h t u) * s ^ 2)
      (𝓝[≠] t) (𝓝 (-(K t * deriv h t) * s ^ 2)) :=
    (hk'.mul hh').neg.mul tendsto_const_nhds
  have hγ' : Tendsto γ (𝓝 t) (𝓝 p) := by rw [← ht]; exact hγ
  have heq : (fun u => slope g t u * ((U u).re + 1)) =ᶠ[𝓝[≠] t]
      (fun u => -(K u * slope h t u) * s ^ 2) := by
    filter_upwards [hcircle.filter_mono nhdsWithin_le_nhds,
      (hγ'.eventually he).filter_mono nhdsWithin_le_nhds] with u huc hue
    have hunit : ‖U u‖ = 1 := by
      unfold U
      rw [circleRatio_norm hx, huc.2, div_self hr.ne']
    have hi : (‖V u‖ ^ 2 - 1) * ((U u).re + 1) = -(K u * h u) :=
      crossingFactor_identity hunit hue
    have hgu : g u = ‖V u‖ ^ 2 * s ^ 2 := by
      rw [← mul_pow]
      unfold V
      rw [circleRatio_norm hy, div_mul_cancel₀ _ hs.ne']
      rfl
    rw [slope_def_field, slope_def_field, hgu, hgt, hht, sub_zero,
      div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = ((‖V u‖ ^ 2 - 1) * ((U u).re + 1)) * s ^ 2 * (u - t)⁻¹ := by ring
      _ = _ := by rw [hi]; ring
  have hlim := tendsto_nhds_unique (hl.congr' heq) hr'
  rw [hut, Complex.one_re, hkt, zero_mul, neg_zero, zero_mul] at hlim
  exact (mul_ne_zero hreg (add_pos one_pos one_pos).ne') hlim

theorem countable_bad_chartRadii_of_param {x y : X} {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a)
    (γ : ℝ → X) (hγ : Continuous γ)
    (hcircle : ∀ t, γ t ∈ chartCircle x r)
    (hcover : chartCircle x r ⊆ Set.range γ)
    (hxy : ∀ p ∈ chartCircle x r, p ∈ (chartAt ℂ y).source →
      DifferentiableAt ℂ ((chartAt ℂ y) ∘ (chartAt ℂ x).symm) (chartAt ℂ x p))
    (hside : ∀ t, DifferentiableAt ℝ (fun u => circleSide x (γ t) (γ u)) t)
    (han : AnalyticOnNhd ℝ (fun u => chartRadiusSq y (γ u))
      (γ ⁻¹' (chartAt ℂ y).source)) :
    {s : ℝ | s ∈ Set.Ioo a b ∧ ¬ OrientedCircleCrossings x r y s}.Countable := by
  let g : ℝ → ℝ := fun u => chartRadiusSq y (γ u)
  let W := γ ⁻¹' (chartAt ℂ y).source
  have ho : IsOpen W := (chartAt ℂ y).open_source.preimage hγ
  have hc := countable_analytic_critical_values g W ho han
  apply (hc.image Real.sqrt).mono
  rintro s ⟨hs, hbad⟩
  have hspos : 0 < s := lt_of_le_of_lt ha hs.1
  by_contra hnot
  apply hbad
  intro p hp hpy
  obtain ⟨t, rfl⟩ := hcover hp
  refine orientedCrossing_of_regular_circleParam hr hspos hp hpy
    (hxy _ hp hpy.1) γ t hγ.continuousAt rfl
    (Filter.Eventually.of_forall hcircle) (hside t) ?_
  intro hzero
  apply hnot
  refine ⟨g t, ⟨t, ⟨hpy.1, hzero⟩, rfl⟩, ?_⟩
  unfold g chartRadiusSq
  rw [hpy.2, Real.sqrt_sq hspos.le]

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

def circlePoint (c : ℂ) (r t : ℝ) : ℂ :=
  c + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

private theorem circlePoint_analytic (c : ℂ) (r t : ℝ) :
    AnalyticAt ℝ (circlePoint c r) t := by
  let F : ℂ → ℂ := fun z => c + (r : ℂ) * Complex.exp (z * Complex.I)
  have hd : Differentiable ℂ F := by
    unfold F
    fun_prop
  have ha : AnalyticAt ℂ F (t : ℂ) :=
    (hd.differentiableOn (s := Set.univ)).analyticAt univ_mem
  have hb : AnalyticAt ℝ F (t : ℂ) := ha.restrictScalars
  exact hb.comp (Complex.ofRealCLM.analyticAt t)

private theorem circlePoint_dist (c : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    dist (circlePoint c r t) c = r := by
  rw [circlePoint, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp]
  simp

def chartCircleParam (x : X) (r : ℝ) (t : ℝ) : X :=
  (chartAt ℂ x).symm (circlePoint (chartAt ℂ x x) r t)

theorem chartCircleParam_spec (x : X) {r : ℝ} (hr : 0 < r)
    (ht : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    Continuous (chartCircleParam x r) ∧
    (∀ t, chartCircleParam x r t ∈ chartCircle x r) ∧
    chartCircle x r ⊆ Set.range (chartCircleParam x r) ∧
    ∀ t, chartAt ℂ x (chartCircleParam x r t) =
      circlePoint (chartAt ℂ x x) r t := by
  let e := chartAt ℂ x
  let P := circlePoint (e x) r
  have hP (t : ℝ) : P t ∈ e.target :=
    ht (Metric.mem_closedBall.mpr (circlePoint_dist (e x) hr t).le)
  have he (t : ℝ) : e (chartCircleParam x r t) = P t :=
    e.right_inv (hP t)
  refine ⟨?_, ?_, ?_, he⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hc : ContinuousAt e.symm (P t) :=
      e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (hP t))
    exact hc.comp (circlePoint_analytic (e x) r t).continuousAt
  · intro t
    refine ⟨e.map_target (hP t), ?_⟩
    change dist (e (chartCircleParam x r t)) (e x) = r
    rw [he]
    exact circlePoint_dist (e x) hr t
  · intro p hp
    have hn : ‖e p - e x‖ = r := by
      rw [← dist_eq_norm]
      exact hp.2
    refine ⟨Complex.arg (e p - e x), ?_⟩
    have heq : P (Complex.arg (e p - e x)) = e p := by
      unfold P circlePoint
      rw [← hn, Complex.norm_mul_exp_arg_mul_I, add_comm, sub_add_cancel]
    change e.symm (P (Complex.arg (e p - e x))) = p
    rw [heq, e.left_inv hp.1]

/-- For a holomorphic chart transition, the exceptional radii for
oppositely signed transverse crossings form a countable set. This also
allows disjoint charts and transitions carrying an arc into a circle. -/
theorem countable_bad_chartRadii {x y : X} {r a b : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a)
    (ht : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    (hxy : DifferentiableOn ℂ ((chartAt ℂ x).symm.trans (chartAt ℂ y))
      ((chartAt ℂ x).symm.trans (chartAt ℂ y)).source) :
    {s : ℝ | s ∈ Set.Ioo a b ∧ ¬ OrientedCircleCrossings x r y s}.Countable := by
  let e := chartAt ℂ x
  let f := chartAt ℂ y
  let T := e.symm.trans f
  let P := circlePoint (e x) r
  let γ := chartCircleParam x r
  obtain ⟨hc, hm, hsur, he⟩ := chartCircleParam_spec x hr ht
  have hP (t : ℝ) : AnalyticAt ℝ P t := circlePoint_analytic (e x) r t
  have htarget (t : ℝ) : P t ∈ e.target :=
    ht (Metric.mem_closedBall.mpr (circlePoint_dist (e x) hr t).le)
  have htrans : DifferentiableOn ℂ T T.source := hxy
  refine countable_bad_chartRadii_of_param hr ha γ hc hm hsur ?_ ?_ ?_
  · intro p hp hpf
    have hpT : e p ∈ T.source := by
      refine ⟨e.map_source hp.1, ?_⟩
      change e.symm (e p) ∈ f.source
      rw [e.left_inv hp.1]
      exact hpf
    exact htrans.differentiableAt (T.open_source.mem_nhds hpT)
  · intro t
    let D := (e (γ t) - e x)⁻¹
    have hA : AnalyticAt ℝ (fun u => (P u - e x) * D) t :=
      ((hP t).sub analyticAt_const).mul analyticAt_const
    have hI : AnalyticAt ℝ (fun u => ((P u - e x) * D).im) t :=
      (Complex.imCLM.analyticAt _).comp hA
    have hfun : (fun u => circleSide x (γ t) (γ u)) =
        (fun u => ((P u - e x) * D).im) := by
      funext u
      have hu : e (γ u) = P u := he u
      change ((e (γ u) - e x) / (e (γ t) - e x)).im = _
      rw [hu, div_eq_mul_inv]
    rw [hfun]
    exact hI.differentiableAt
  · intro t htf
    have htT : P t ∈ T.source := ⟨htarget t, htf⟩
    have hA : AnalyticAt ℂ T (P t) :=
      htrans.analyticAt (T.open_source.mem_nhds htT)
    have hB : AnalyticAt ℝ T (P t) := hA.restrictScalars
    have hC : AnalyticAt ℝ (fun u => f (γ u)) t := hB.comp (hP t)
    let Z : ℝ → ℂ := fun u => f (γ u) - f y
    have hZ : AnalyticAt ℝ Z t := hC.sub analyticAt_const
    have hre : AnalyticAt ℝ (fun u => (Z u).re) t :=
      (Complex.reCLM.analyticAt _).comp hZ
    have him : AnalyticAt ℝ (fun u => (Z u).im) t :=
      (Complex.imCLM.analyticAt _).comp hZ
    have hfun : (fun u => chartRadiusSq y (γ u)) =
        (fun u => (Z u).re * (Z u).re + (Z u).im * (Z u).im) := by
      funext u
      unfold chartRadiusSq
      rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    rw [hfun]
    exact (hre.mul hre).add (him.mul him)

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem chartCircle_not_interior {x p : X} {r : ℝ} (hr : 0 < r)
    (hp : p ∈ chartCircle x r) : p ∉ interior (chartDisk x r) := by
  intro hint
  let e := chartAt ℂ x
  let L : ℝ → ℂ := fun t => e x + (t : ℂ) * (e p - e x)
  have hL : ContinuousAt L 1 := by
    unfold L
    fun_prop
  have h1 : L 1 = e p := by
    unfold L
    rw [Complex.ofReal_one, one_mul, add_comm, sub_add_cancel]
  have ht : L 1 ∈ e.target := by
    rw [h1]
    exact e.map_source hp.1
  have hi : ContinuousAt e.symm (L 1) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht)
  have hm : e.symm (L 1) ∈ interior (chartDisk x r) := by
    rw [h1, e.left_inv hp.1]
    exact hint
  have hn : ∀ᶠ t in 𝓝 (1 : ℝ), L t ∈ e.target ∧
      e.symm (L t) ∈ interior (chartDisk x r) := by
    exact Filter.inter_mem (hL.preimage_mem_nhds (e.open_target.mem_nhds ht))
      ((hi.comp hL).preimage_mem_nhds (isOpen_interior.mem_nhds hm))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (show {t : ℝ | L t ∈ e.target ∧ e.symm (L t) ∈ interior (chartDisk x r)}
      ∈ 𝓝 (1 : ℝ) from hn)
  let t := 1 + δ / 2
  have hgt : 1 < t := by unfold t; linarith
  have hmem : t ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    unfold t
    constructor <;> linarith
  obtain ⟨ht', hm'⟩ := hball hmem
  have hd : dist (e (e.symm (L t))) (e x) ≤ r :=
    (show e.symm (L t) ∈ chartDisk x r from interior_subset hm').2
  have hp' : dist (e p) (e x) = r := hp.2
  rw [e.right_inv ht'] at hd
  unfold L at hd
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hgt),
    ← dist_eq_norm, hp'] at hd
  exact (not_lt_of_ge hd) (lt_mul_of_one_lt_left hr hgt)

private theorem crossing_disk_near {x y p : X} {r s σ : ℝ}
    (hy : p ∈ chartCircle y s) (h : circleCrossingSide x r y s p σ) :
    ∀ᶠ z in 𝓝 p, z ∈ chartCircle x r → z ≠ p →
      (z ∈ chartDisk y s ↔ 0 < σ * circleSide x p z) ∧
      (z ∉ interior (chartDisk y s) ↔ 0 < -σ * circleSide x p z) := by
  filter_upwards [h, (chartAt ℂ y).open_source.mem_nhds hy.1] with z hz hzy
  intro hc hne
  rw [neg_mul, neg_pos]
  rcases hz hc hne with hlt | hgt
  · have hi := chartDisk_mem_interior y z s hzy hlt.2
    exact ⟨⟨fun _ => hlt.1, fun _ => interior_subset hi⟩,
      ⟨fun hn => (hn hi).elim, fun hn => (not_lt_of_ge hlt.1.le hn).elim⟩⟩
  · have hn : z ∉ chartDisk y s := fun hm => (not_le.mpr hgt.2) hm.2
    exact ⟨⟨fun hm => (hn hm).elim, fun hp => (not_lt_of_ge hgt.1.le hp).elim⟩,
      ⟨fun _ => hgt.1, fun _ hi => hn (interior_subset hi)⟩⟩

variable {m : ℕ} {c : Fin m → X} {r : Fin m → ℝ}

private theorem diskRegion_previous {i j : Fin m} {p : X} (hij : i ≤ j)
    (hj : p ∈ diskRegion c r j) (hi : p ∈ chartDisk (c i) (r i)) :
    p ∈ diskRegion c r i := by
  refine ⟨hi, ?_⟩
  intro h
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
  exact hj.2 (Set.mem_iUnion.mpr ⟨⟨l.val, lt_of_lt_of_le l.property hij⟩, hl⟩)

theorem diskRegion_interior_cover
    (hc : ∀ p : X, ∃ i, p ∈ interior (chartDisk (c i) (r i))) (p : X) :
    ∃ i, p ∈ diskRegion c r i ∧ p ∈ interior (chartDisk (c i) (r i)) := by
  classical
  let s := Finset.univ.filter (fun i : Fin m =>
    p ∈ interior (chartDisk (c i) (r i)))
  have hs (i : Fin m) : i ∈ s ↔ p ∈ interior (chartDisk (c i) (r i)) := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨j, hj⟩ := hc p
  have hne : s.Nonempty := ⟨j, (hs j).mpr hj⟩
  let i := s.min' hne
  have hi := (hs i).mp (s.min'_mem hne)
  refine ⟨i, ⟨interior_subset hi, ?_⟩, hi⟩
  intro h
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp h
  exact (not_le.mpr l.property) (s.min'_le l.val ((hs l.val).mpr hl))

private theorem diskRegion_pair_germ [T2Space X]
    (ht : ∀ l, Metric.closedBall (chartAt ℂ (c l) (c l)) (r l) ⊆
      (chartAt ℂ (c l)).target)
    {i j k : Fin m} {p : X} (hij : i < j) (hr : 0 < r i)
    (hj : p ∈ diskRegion c r j)
    (hother : ∀ l, l < j → p ∈ diskRegion c r l → l = i ∨ l = k) :
    ∀ᶠ z in 𝓝 p, z ∈ chartCircle (c i) (r i) →
      (z ∈ diskRegion c r i ∩ diskRegion c r j ↔
        z ∈ chartDisk (c j) (r j) ∧
        (k < j → z ∉ interior (chartDisk (c k) (r k)))) := by
  have hnear : ∀ᶠ z in 𝓝 p, ∀ l : Fin m, l < j →
      z ∈ chartDisk (c l) (r l) → l = i ∨ l = k := by
    refine Filter.eventually_all.mpr ?_
    intro l
    by_cases h : p ∈ chartDisk (c l) (r l)
    · exact Filter.Eventually.of_forall fun _ hlj _ =>
        hother l hlj (diskRegion_previous hlj.le hj h)
    · filter_upwards [(chartDisk_isClosed (c l) (r l) (ht l)).isOpen_compl.mem_nhds h]
        with z hz
      exact fun _ hm => (hz hm).elim
  filter_upwards [hnear] with z hz
  intro hcircle
  constructor
  · intro h
    refine ⟨h.2.1, ?_⟩
    intro hkj hm
    exact h.2.2 (Set.mem_iUnion.mpr ⟨⟨k, hkj⟩, hm⟩)
  · rintro ⟨hd, hk⟩
    have hzj : z ∈ diskRegion c r j := by
      refine ⟨hd, ?_⟩
      intro h
      obtain ⟨⟨l, hlj⟩, hl⟩ := Set.mem_iUnion.mp h
      change z ∈ interior (chartDisk (c l) (r l)) at hl
      rcases hz l hlj (interior_subset hl) with he | he
      · subst l
        exact chartCircle_not_interior hr hcircle hl
      · subst l
        exact hk hlj hl
    exact ⟨diskRegion_previous hij.le hzj ⟨hcircle.1, hcircle.2.le⟩, hzj⟩

/-- A signed endpoint of a closed overlap on its earlier coordinate
circle. Positive sign means that the positive direction enters the overlap. -/
def CircleEnd (x : X) (r : ℝ) (K : Set X) (p : X) (σ : ℝ) : Prop :=
  p ∈ K ∧ ∀ᶠ z in 𝓝 p, z ∈ chartCircle x r → z ≠ p →
    (z ∈ K ↔ 0 < σ * circleSide x p z)

/-- At a point belonging to exactly three regions, the three signed
ends agree with the oriented boundary of the ordered triangle `[i,j,k]`.
The last disk contains the point in its interior by the covering property. -/
theorem diskRegion_triple_sides [T2Space X]
    (hr : ∀ l, 0 < r l)
    (ht : ∀ l, Metric.closedBall (chartAt ℂ (c l) (c l)) (r l) ⊆
      (chartAt ℂ (c l)).target)
    (hc : ∀ p : X, ∃ l, p ∈ interior (chartDisk (c l) (r l)))
    {i j k : Fin m} {p : X} (hij : i < j) (hjk : j < k)
    (hi : p ∈ diskRegion c r i) (hj : p ∈ diskRegion c r j)
    (hk : p ∈ diskRegion c r k)
    (honly : ∀ l, p ∈ diskRegion c r l → l = i ∨ l = j ∨ l = k)
    (hcross : OrientedCircleCrossings (c i) (r i) (c j) (r j)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      CircleEnd (c i) (r i) (diskRegion c r i ∩ diskRegion c r j) p σ ∧
      CircleEnd (c i) (r i) (diskRegion c r i ∩ diskRegion c r k) p (-σ) ∧
      CircleEnd (c j) (r j) (diskRegion c r j ∩ diskRegion c r k) p σ := by
  have hik := lt_trans hij hjk
  have hci := diskRegion_overlap_circle hij hi hj
  have hcj := diskRegion_overlap_circle hjk hj hk
  have hki : p ∈ interior (chartDisk (c k) (r k)) := by
    obtain ⟨l, hl, hl'⟩ := diskRegion_interior_cover hc p
    rcases honly l hl with he | he | he
    · subst l
      exact (chartCircle_not_interior (hr i) hci hl').elim
    · subst l
      exact (chartCircle_not_interior (hr j) hcj hl').elim
    · subst l
      exact hl'
  have hlow (l : Fin m) (hl : l < k) (hm : p ∈ diskRegion c r l) :
      l = i ∨ l = j := by
    rcases honly l hm with he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · exact (hl.ne he).elim
  have gij := diskRegion_pair_germ (k := j) ht hij (hr i) hj
    (fun l hl hm => hlow l (lt_trans hl hjk) hm)
  have gik := diskRegion_pair_germ (k := j) ht hik (hr i) hk hlow
  have gjk := diskRegion_pair_germ (k := i) ht hjk (hr j) hk
    (fun l hl hm => (hlow l hl hm).symm)
  obtain ⟨σ, hσ, hs, hs'⟩ := hcross p hci hcj
  have hside := crossing_disk_near hcj hs
  have hside' := crossing_disk_near hci hs'
  have hkn : ∀ᶠ z in 𝓝 p, z ∈ chartDisk (c k) (r k) :=
    mem_interior_iff_mem_nhds.mp hki
  refine ⟨σ, hσ, ⟨⟨hi, hj⟩, ?_⟩, ⟨⟨hi, hk⟩, ?_⟩, ⟨⟨hj, hk⟩, ?_⟩⟩
  · filter_upwards [gij, hside] with z hg hs0
    intro hz hn
    rw [hg hz]
    exact ⟨fun h => (hs0 hz hn).1.mp h.1,
      fun h => ⟨(hs0 hz hn).1.mpr h, fun hlt => (lt_irrefl j hlt).elim⟩⟩
  · filter_upwards [gik, hside, hkn] with z hg hs0 hzk
    intro hz hn
    rw [hg hz]
    exact ⟨fun h => (hs0 hz hn).2.mp (h.2 hjk),
      fun h => ⟨hzk, fun _ => (hs0 hz hn).2.mpr h⟩⟩
  · filter_upwards [gjk, hside', hkn] with z hg hs0 hzk
    intro hz hn
    have he := (hs0 hz hn).2
    rw [neg_neg] at he
    rw [hg hz]
    exact ⟨fun h => he.mp (h.2 hik), fun h => ⟨hzk, fun _ => he.mpr h⟩⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

private theorem circleRatio_param {x : X} {r : ℝ} (hr : 0 < r)
    (ht : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    (a b : ℝ) :
    circleRatio x (chartCircleParam x r a) (chartCircleParam x r b) =
      Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨_, _, _, he⟩ := chartCircleParam_spec x hr ht
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  unfold circleRatio
  rw [he b, he a]
  unfold circlePoint
  rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_mul_left _ _ hr',
    Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private theorem circleSide_injective_near {x p z w : X} {r σ : ℝ}
    (hr : 0 < r) (hp : p ∈ chartCircle x r) (hσ : σ ≠ 0)
    (hz : z ∈ chartCircle x r) (hw : w ∈ chartCircle x r)
    (hzr : 0 < (circleRatio x p z).re)
    (hwr : 0 < (circleRatio x p w).re)
    (he : σ * circleSide x p z = σ * circleSide x p w) : z = w := by
  let u := circleRatio x p z
  let v := circleRatio x p w
  have hi : u.im = v.im := mul_left_cancel₀ hσ he
  have hu : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    unfold u
    rw [circleRatio_norm hp, hz.2, div_self hr.ne', one_pow]
  have hv : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    unfold v
    rw [circleRatio_norm hp, hw.2, div_self hr.ne', one_pow]
  have heq : u = v := by
    apply Complex.ext
    · rw [hi] at hu
      have hprod : (u.re - v.re) * (u.re + v.re) = 0 := by
        nlinarith only [hu, hv]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
        (add_pos hzr hwr).ne')
    · exact hi
  let d := chartAt ℂ x p - chartAt ℂ x x
  have hd : d ≠ 0 := circleRatio_denom hr hp
  have hmul := congrArg (fun a : ℂ => a * d) heq
  change (chartAt ℂ x z - chartAt ℂ x x) / d * d =
    (chartAt ℂ x w - chartAt ℂ x x) / d * d at hmul
  rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd] at hmul
  exact (chartAt ℂ x).injOn hz.1 hw.1 (sub_left_inj.mp hmul)

private theorem circle_traversal_local_image {x : X} {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ≠ 0) (γ : ℝ → X) (hc : Continuous γ)
    (hm : ∀ t, γ t ∈ chartCircle x r)
    (hs : ∀ t u, σ * circleSide x (γ t) (γ u) = Real.sin (u - t))
    (t : ℝ) (U : Set ℝ) (hU : U ∈ 𝓝 t) :
    ∀ᶠ z in 𝓝 (γ t), z ∈ chartCircle x r → ∃ u ∈ U, γ u = z := by
  let p := γ t
  let f : X → ℝ := fun z => σ * circleSide x p z
  have hp : p ∈ chartCircle x r := hm t
  have hratio := circleRatio_continuousAt hr hp
  have hre : ContinuousAt (fun z => (circleRatio x p z).re) p :=
    Complex.continuous_re.continuousAt.comp hratio
  have hpos : 0 < (circleRatio x p p).re := by
    rw [circleRatio_self hr hp, Complex.one_re]
    exact one_pos
  have hnear : ∀ᶠ z in 𝓝 p, 0 < (circleRatio x p z).re :=
    hre.preimage_mem_nhds (Ioi_mem_nhds hpos)
  have hf : ContinuousAt f p :=
    (show ContinuousAt (fun _ : X => σ) p from continuousAt_const).mul
      (Complex.continuous_im.continuousAt.comp hratio)
  have hft (u : ℝ) : f (γ u) = Real.sin (u - t) := hs t u
  have hf0 : f p = 0 := by
    change f (γ t) = 0
    rw [hft, sub_self, Real.sin_zero]
  have hcont : Continuous (fun u => f (γ u)) := by
    rw [show (fun u => f (γ u)) = (fun u => Real.sin (u - t)) from
      funext hft]
    fun_prop
  have hγ : Tendsto γ (𝓝 t) (𝓝 p) := hc.continuousAt
  have hgood : ∀ᶠ u in 𝓝 t, u ∈ U ∧ 0 < (circleRatio x p (γ u)).re :=
    (show ∀ᶠ u in 𝓝 t, u ∈ U from hU).and (hγ.eventually hnear)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (show {u : ℝ | u ∈ U ∧ 0 < (circleRatio x p (γ u)).re} ∈ 𝓝 t
      from hgood)
  let δ := min ε Real.pi / 2
  have hδ : 0 < δ := half_pos (lt_min hε Real.pi_pos)
  have hδε : δ < ε := lt_of_lt_of_le
    (half_lt_self (lt_min hε Real.pi_pos)) (min_le_left _ _)
  have hδπ : δ < Real.pi := lt_of_lt_of_le
    (half_lt_self (lt_min hε Real.pi_pos)) (min_le_right _ _)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  have hl : f (γ (t - δ)) < f p := by
    rw [hf0, hft, show t - δ - t = -δ by ring, Real.sin_neg]
    exact neg_neg_of_pos hsin
  have hh : f p < f (γ (t + δ)) := by
    rw [hf0, hft, add_sub_cancel_left]
    exact hsin
  have hab : t - δ ≤ t + δ := by linarith
  filter_upwards [hnear, hf.preimage_mem_nhds (Ioo_mem_nhds hl hh)]
    with z hzr hzf
  intro hz
  have hzf' : f z ∈ Set.Ioo (f (γ (t - δ))) (f (γ (t + δ))) := hzf
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show f z ∈ Set.Icc (f (γ (t - δ))) (f (γ (t + δ))) from
      ⟨hzf'.1.le, hzf'.2.le⟩)
  have hub : u ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hgu := hball hub
  exact ⟨u, hgu.1, circleSide_injective_near hr hp hσ (hm u) hz
    hgu.2 hzr he⟩

theorem exists_oriented_circle_traversal {x p : X} {r σ : ℝ}
    (hr : 0 < r)
    (ht : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    (hp : p ∈ chartCircle x r) (hσ : σ = 1 ∨ σ = -1) :
    ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = p ∧
      (∃ T : ℝ, 0 < T ∧ γ T = p) ∧
      (∀ t, γ t ∈ chartCircle x r) ∧
      (∀ t : ℝ, ∀ᶠ u in 𝓝 t,
        (u < t → σ * circleSide x (γ t) (γ u) < 0) ∧
        (t < u → 0 < σ * circleSide x (γ t) (γ u))) ∧
      ∀ (t : ℝ) (U : Set ℝ), U ∈ 𝓝 t →
        ∀ᶠ z in 𝓝 (γ t), z ∈ chartCircle x r → ∃ u ∈ U, γ u = z := by
  obtain ⟨hc, hm, hsur, _⟩ := chartCircleParam_spec x hr ht
  obtain ⟨a, ha⟩ := hsur hp
  let γ : ℝ → X := fun t => chartCircleParam x r (a + σ * t)
  have hγ : Continuous γ := hc.comp
    (show Continuous (fun t : ℝ => a + σ * t) by fun_prop)
  have hzero : γ 0 = p := by
    unfold γ
    rw [mul_zero, add_zero, ha]
  have hmem (t : ℝ) : γ t ∈ chartCircle x r := hm _
  have hσ0 : σ ≠ 0 := by
    rcases hσ with h | h <;> rw [h] <;> simp
  have hratio (t u : ℝ) : circleRatio x (γ t) (γ u) =
      Complex.exp (((σ * (u - t) : ℝ) : ℂ) * Complex.I) := by
    unfold γ
    rw [circleRatio_param hr ht,
      show a + σ * u - (a + σ * t) = σ * (u - t) by ring]
  have hs (t u : ℝ) : σ * circleSide x (γ t) (γ u) = Real.sin (u - t) := by
    change σ * (circleRatio x (γ t) (γ u)).im = _
    rw [hratio, Complex.exp_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one,
      sub_zero, add_zero, Real.exp_zero, one_mul]
    rcases hσ with h | h
    · rw [h, one_mul, one_mul]
    · rw [h, neg_one_mul, neg_one_mul, Real.sin_neg, neg_neg]
  have hperiod : γ (2 * Real.pi) = p := by
    by_contra hne
    have hn : γ (2 * Real.pi) ≠ γ 0 := by rw [hzero]; exact hne
    apply circleRatio_ne_one hr (hmem 0) (hmem (2 * Real.pi)) hn
    rw [hratio, sub_zero]
    have he : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [two_mul, Complex.ofReal_add, ← two_mul, Complex.exp_two_pi_mul_I]
    rcases hσ with h | h
    · rw [h, one_mul, he]
    · rw [h, neg_one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        he, inv_one]
  refine ⟨γ, hγ, hzero, ⟨2 * Real.pi, mul_pos two_pos Real.pi_pos, hperiod⟩,
    hmem, ?_, circle_traversal_local_image hr hσ0 γ hγ hmem hs⟩
  intro t
  filter_upwards [Metric.ball_mem_nhds t Real.pi_pos] with u hu
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
  rw [hs]
  constructor
  · intro hut
    have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hut)
      (show t - u < Real.pi by linarith [hu.1])
    rw [← neg_sub t u, Real.sin_neg]
    exact neg_neg_of_pos hpos
  · intro htu
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr htu) hu.2

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

private theorem real_left_near {t : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ u in 𝓝 t, P u) : ∃ u, u < t ∧ P u := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (show {u : ℝ | P u} ∈ 𝓝 t from h)
  refine ⟨t - δ / 2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem real_right_near {t : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ u in 𝓝 t, P u) : ∃ u, t < u ∧ P u := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (show {u : ℝ | P u} ∈ 𝓝 t from h)
  refine ⟨t + δ / 2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem first_closed_interval {K : Set ℝ} (hK : IsClosed K)
    {T : ℝ} (hT : 0 < T)
    (h0 : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ K ↔ 0 ≤ u)
    (hret : ∀ᶠ u in 𝓝 T, u ∈ K ↔ T ≤ u) :
    ∃ a : ℝ, 0 < a ∧ Set.Icc 0 a ⊆ K ∧ ¬ (∀ᶠ u in 𝓝 a, u ∈ K) := by
  let S : Set ℝ := {u | 0 < u ∧ u ∉ K}
  have hne : S.Nonempty := by
    obtain ⟨u, hut, hu, hu'⟩ := real_left_near
      (hret.and (show ∀ᶠ u in 𝓝 T, 0 < u from Ioi_mem_nhds hT))
    exact ⟨u, hu', fun hm => (not_le.mpr hut) (hu.mp hm)⟩
  have hb : BddBelow S := ⟨0, fun _ hu => hu.1.le⟩
  let a := sInf S
  have hle (u : ℝ) (hu : u ∈ S) : a ≤ u := csInf_le hb hu
  have ha : 0 < a := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (show {u : ℝ | u ∈ K ↔ 0 ≤ u} ∈ 𝓝 (0 : ℝ) from h0)
    apply lt_of_lt_of_le hδ
    apply le_csInf hne
    intro u hu
    by_contra hn
    have hm : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact lt_of_not_ge hn
    exact hu.2 ((hball hm).mpr hu.1.le)
  have hbefore (u : ℝ) (hu : 0 < u) (hua : u < a) : u ∈ K := by
    by_contra hn
    exact (not_le.mpr hua) (hle u ⟨hu, hn⟩)
  have ham : a ∈ K := by
    by_contra hn
    have he : ∀ᶠ u in 𝓝 a, 0 < u ∧ u ∉ K :=
      Filter.inter_mem (Ioi_mem_nhds ha) (hK.isOpen_compl.mem_nhds hn)
    obtain ⟨u, hua, hu, hn'⟩ := real_left_near he
    exact hn' (hbefore u hu hua)
  refine ⟨a, ha, ?_, ?_⟩
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with he | hp
    · subst u
      exact h0.self_of_nhds.mpr le_rfl
    · rcases lt_or_eq_of_le hu.2 with hl | he
      · exact hbefore u hp hl
      · rw [he]
        exact ham
  · intro hn
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (show K ∈ 𝓝 a from hn)
    have hge : a + δ ≤ a := by
      apply le_csInf hne
      intro u hu
      by_contra hnu
      have hm : u ∈ Metric.ball a δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hle u hu, lt_of_not_ge hnu]
      exact hu.2 (hball hm)
    linarith

private theorem traversal_end_trace {x : X} {r σ : ℝ} {K : Set X}
    (hr : 0 < r) (γ : ℝ → X) (hc : Continuous γ)
    (hm : ∀ t, γ t ∈ chartCircle x r)
    (hs : ∀ t : ℝ, ∀ᶠ u in 𝓝 t,
      (u < t → σ * circleSide x (γ t) (γ u) < 0) ∧
      (t < u → 0 < σ * circleSide x (γ t) (γ u))) (t : ℝ) :
    (CircleEnd x r K (γ t) σ → ∀ᶠ u in 𝓝 t, γ u ∈ K ↔ t ≤ u) ∧
    (CircleEnd x r K (γ t) (-σ) → ∀ᶠ u in 𝓝 t, γ u ∈ K ↔ u ≤ t) := by
  have hz (u : ℝ) (he : γ u = γ t) : σ * circleSide x (γ t) (γ u) = 0 := by
    rw [he]
    change σ * (circleRatio x (γ t) (γ t)).im = 0
    rw [circleRatio_self hr (hm t), Complex.one_im, mul_zero]
  have hp : Tendsto γ (𝓝 t) (𝓝 (γ t)) := hc.continuousAt
  constructor
  · intro h
    filter_upwards [hs t, hp.eventually h.2] with u hu he
    rcases lt_trichotomy u t with hlt | heq | hgt
    · have hn : γ u ≠ γ t := fun e => (hu.1 hlt).ne (hz u e)
      rw [he (hm u) hn]
      exact iff_of_false (not_lt_of_ge (hu.1 hlt).le) (not_le.mpr hlt)
    · subst u
      exact iff_of_true h.1 le_rfl
    · have hn : γ u ≠ γ t := fun e => (hu.2 hgt).ne' (hz u e)
      rw [he (hm u) hn]
      exact iff_of_true (hu.2 hgt) hgt.le
  · intro h
    filter_upwards [hs t, hp.eventually h.2] with u hu he
    rcases lt_trichotomy u t with hlt | heq | hgt
    · have hn : γ u ≠ γ t := fun e => (hu.1 hlt).ne (hz u e)
      rw [he (hm u) hn, neg_mul, neg_pos]
      exact iff_of_true (hu.1 hlt) hlt.le
    · subst u
      exact iff_of_true h.1 le_rfl
    · have hn : γ u ≠ γ t := fun e => (hu.2 hgt).ne' (hz u e)
      rw [he (hm u) hn, neg_mul, neg_pos]
      exact iff_of_false (not_lt_of_ge (hu.2 hgt).le) (not_le.mpr hgt)

theorem exists_paired_circle_end [T2Space X] {x p : X} {r σ : ℝ} {K : Set X}
    (hr : 0 < r)
    (ht : Metric.closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target)
    (hK : IsClosed K) (hsub : K ⊆ chartCircle x r)
    (hbd : ∀ z ∈ K, (∀ᶠ w in 𝓝 z, w ∈ chartCircle x r → w ∈ K) ∨
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ CircleEnd x r K z τ)
    (hσ : σ = 1 ∨ σ = -1) (hp : CircleEnd x r K p σ) :
    ∃ q : X, q ≠ p ∧ CircleEnd x r K q (-σ) ∧
      ∃ B : Set X, p ∈ B ∧ q ∈ B ∧ B ⊆ K ∧ IsPreconnected B ∧ IsClosed B ∧
        (∀ z ∈ B, ∀ᶠ w in 𝓝 z, w ∈ K → w ∈ B) ∧
        ∀ z ∈ B, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → CircleEnd x r K z τ →
          (z = p ∧ τ = σ) ∨ (z = q ∧ τ = -σ) := by
  obtain ⟨γ, hc, hzero, ⟨T, hT, hret⟩, hm, hs, him⟩ :=
    exists_oriented_circle_traversal hr ht (hsub hp.1) hσ
  have trace := traversal_end_trace (K := K) hr γ hc hm hs
  have hstart : CircleEnd x r K (γ 0) σ := by rw [hzero]; exact hp
  have hfinish : CircleEnd x r K (γ T) σ := by rw [hret]; exact hp
  have h0 := (trace 0).1 hstart
  obtain ⟨a, ha, hI, hgap⟩ := first_closed_interval
    (hK.preimage hc) hT h0 ((trace T).1 hfinish)
  have hmem (t : ℝ) (ht' : t ∈ Set.Icc 0 a) : γ t ∈ K := hI ht'
  have hpos (t : ℝ) (ht' : t ∈ Set.Icc 0 a)
      (he : CircleEnd x r K (γ t) σ) : t = 0 := by
    by_contra hn
    have hlt := lt_of_le_of_ne ht'.1 (Ne.symm hn)
    obtain ⟨u, hut, hu, hu'⟩ := real_left_near
      (((trace t).1 he).and
        (show ∀ᶠ u in 𝓝 t, 0 < u from Ioi_mem_nhds hlt))
    exact (not_le.mpr hut) (hu.mp (hmem u ⟨hu'.le, hut.le.trans ht'.2⟩))
  have hneg (t : ℝ) (ht' : t ∈ Set.Icc 0 a)
      (he : CircleEnd x r K (γ t) (-σ)) : t = a := by
    by_contra hn
    have hlt := lt_of_le_of_ne ht'.2 hn
    obtain ⟨u, htu, hu, hu'⟩ := real_right_near
      (((trace t).2 he).and
        (show ∀ᶠ u in 𝓝 t, u < a from Iio_mem_nhds hlt))
    exact (not_le.mpr htu) (hu.mp (hmem u ⟨ht'.1.trans htu.le, hu'.le⟩))
  have sign_cases (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) : τ = σ ∨ τ = -σ := by
    rcases hσ with h | h <;> rcases hτ with h' | h' <;> simp [h, h']
  have haI : a ∈ Set.Icc 0 a := ⟨ha.le, le_rfl⟩
  have hend : CircleEnd x r K (γ a) (-σ) := by
    rcases hbd (γ a) (hmem a haI) with hi | ⟨τ, hτ, he⟩
    · exfalso
      apply hgap
      have hca : Tendsto γ (𝓝 a) (𝓝 (γ a)) := hc.continuousAt
      filter_upwards [hca.eventually hi] with u hu
      exact hu (hm u)
    · rcases sign_cases τ hτ with h | h
      · rw [h] at he
        exact (ha.ne' (hpos a haI he)).elim
      · rw [h] at he
        exact he
  have hne : γ a ≠ p := by
    intro he
    have he' : CircleEnd x r K (γ a) σ := by rw [he]; exact hp
    exact ha.ne' (hpos a haI he')
  let B := γ '' Set.Icc 0 a
  have hB : B ⊆ K := by
    rintro _ ⟨t, ht', rfl⟩
    exact hmem t ht'
  have hconn : IsPreconnected B := isPreconnected_Icc.image γ hc.continuousOn
  have hclosed : IsClosed B := (isCompact_Icc.image hc).isClosed
  refine ⟨γ a, hne, hend, B, ⟨0, ⟨le_rfl, ha.le⟩, hzero⟩,
    ⟨a, haI, rfl⟩, hB, hconn, hclosed, ?_, ?_⟩
  · rintro _ ⟨t, ht', rfl⟩
    have hlo : ∀ᶠ u in 𝓝 t, γ u ∈ K → 0 ≤ u := by
      rcases eq_or_lt_of_le ht'.1 with he | hlt
      · subst t
        exact h0.mono fun _ hu => hu.mp
      · filter_upwards [Ioi_mem_nhds hlt] with u hu
        exact fun _ => le_of_lt (show 0 < u from hu)
    have hhi : ∀ᶠ u in 𝓝 t, γ u ∈ K → u ≤ a := by
      rcases lt_or_eq_of_le ht'.2 with hlt | he
      · filter_upwards [Iio_mem_nhds hlt] with u hu
        exact fun _ => le_of_lt (show u < a from hu)
      · subst t
        exact ((trace a).2 hend).mono fun _ hu => hu.mp
    let U : Set ℝ := {u | γ u ∈ K → u ∈ Set.Icc 0 a}
    have hU : U ∈ 𝓝 t := by
      filter_upwards [hlo, hhi] with u hl hh
      exact fun hu => ⟨hl hu, hh hu⟩
    filter_upwards [him t U hU] with w hw
    intro hwK
    obtain ⟨u, hu, he⟩ := hw (hsub hwK)
    have huK : γ u ∈ K := by rw [he]; exact hwK
    exact ⟨u, hu huK, he⟩
  · rintro _ ⟨t, ht', rfl⟩ τ hτ he
    rcases sign_cases τ hτ with h | h
    · rw [h] at he
      exact Or.inl ⟨by rw [hpos t ht' he, hzero], h⟩
    · rw [h] at he
      exact Or.inr ⟨by rw [hneg t ht' he], h⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open Filter
open scoped Topology

universe u

variable {X : Type u} [TopologicalSpace X]
variable {m : ℕ}

def regionTriplePoints (K : Fin m → Set X) : Set X :=
  {p | ∃ i j k : Fin m, i < j ∧ j < k ∧ p ∈ K i ∧ p ∈ K j ∧ p ∈ K k}

variable [ChartedSpace ℂ X] {c : Fin m → X} {r : Fin m → ℝ}

theorem diskRegion_triplePoints_finite [T2Space X]
    (ht : ∀ l, Metric.closedBall (chartAt ℂ (c l) (c l)) (r l) ⊆
      (chartAt ℂ (c l)).target)
    (hcross : ∀ i j, i < j → OrientedCircleCrossings (c i) (r i) (c j) (r j)) :
    (regionTriplePoints (diskRegion c r)).Finite := by
  let J := {d : Fin m × Fin m // d.1 < d.2}
  let S (d : J) := chartCircle (c d.val.1) (r d.val.1) ∩
    chartCircle (c d.val.2) (r d.val.2)
  have hf : (⋃ d : J, S d).Finite := by
    apply Set.finite_iUnion
    intro d
    exact finite_circle_crossings (ht d.val.1) (ht d.val.2)
      (hcross _ _ d.property)
  apply hf.subset
  rintro p ⟨i, j, k, hij, hjk, hi, hj, hk⟩
  exact Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩,
    diskRegion_overlap_circle hij hi hj, diskRegion_overlap_circle hjk hj hk⟩

theorem diskRegion_triple_only
    (htr : ∀ i j k, i < j → j < k → ∀ p : X,
      p ∈ chartCircle (c i) (r i) → p ∈ chartCircle (c j) (r j) →
      p ∉ chartCircle (c k) (r k))
    {i j k : Fin m} {p : X} (hij : i < j) (hjk : j < k)
    (hi : p ∈ diskRegion c r i) (hj : p ∈ diskRegion c r j)
    (hk : p ∈ diskRegion c r k) :
    ∀ l, p ∈ diskRegion c r l → l = i ∨ l = j ∨ l = k := by
  intro l hl
  have hci := diskRegion_overlap_circle hij hi hj
  have hcj := diskRegion_overlap_circle hjk hj hk
  rcases lt_trichotomy l i with hli | hli | hil
  · exact (htr l i j hli hij p (diskRegion_overlap_circle hli hl hi)
      hci hcj).elim
  · exact Or.inl hli
  rcases lt_trichotomy l j with hlj | hlj | hjl
  · exact (htr i l j hil hlj p hci (diskRegion_overlap_circle hlj hl hj)
      hcj).elim
  · exact Or.inr (Or.inl hlj)
  rcases lt_trichotomy l k with hlk | hlk | hkl
  · exact (htr i j l hij hjl p hci hcj
      (diskRegion_overlap_circle hlk hl hk)).elim
  · exact Or.inr (Or.inr hlk)
  · exact (htr i j k hij hjk p hci hcj
      (diskRegion_overlap_circle hkl hk hl)).elim

private theorem circleEnd_not_relative_interior {x p : X} {s σ : ℝ}
    {K : Set X} (hs : 0 < s)
    (ht : Metric.closedBall (chartAt ℂ x x) s ⊆ (chartAt ℂ x).target)
    (hp : p ∈ chartCircle x s) (hσ : σ = 1 ∨ σ = -1)
    (he : CircleEnd x s K p σ) :
    ¬ (∀ᶠ z in 𝓝 p, z ∈ chartCircle x s → z ∈ K) := by
  intro hfull
  obtain ⟨γ, hc, hzero, _, hm, hside, _⟩ :=
    exists_oriented_circle_traversal hs ht hp hσ
  have hstart : CircleEnd x s K (γ 0) σ := by rw [hzero]; exact he
  have htrace := (traversal_end_trace (K := K) hs γ hc hm hside 0).1 hstart
  have hlim : Tendsto γ (𝓝 0) (𝓝 p) := by
    rw [← hzero]
    exact hc.continuousAt
  obtain ⟨u, hu, hu', hu''⟩ := real_left_near
    (htrace.and (hlim.eventually hfull))
  exact (not_le.mpr hu) (hu'.mp (hu'' (hm u)))

theorem diskRegion_pair_cases [T2Space X]
    (hr : ∀ l, 0 < r l)
    (ht : ∀ l, Metric.closedBall (chartAt ℂ (c l) (c l)) (r l) ⊆
      (chartAt ℂ (c l)).target)
    (hc : ∀ p : X, ∃ l, p ∈ interior (chartDisk (c l) (r l)))
    (hcross : ∀ i j, i < j → OrientedCircleCrossings (c i) (r i) (c j) (r j))
    (htr : ∀ i j k, i < j → j < k → ∀ p : X,
      p ∈ chartCircle (c i) (r i) → p ∈ chartCircle (c j) (r j) →
      p ∉ chartCircle (c k) (r k))
    {i j : Fin m} {p : X} (hij : i < j)
    (hp : p ∈ diskRegion c r i ∩ diskRegion c r j) :
    (p ∈ regionTriplePoints (diskRegion c r) ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        CircleEnd (c i) (r i) (diskRegion c r i ∩ diskRegion c r j) p σ) ∨
    (p ∉ regionTriplePoints (diskRegion c r) ∧
      ∀ᶠ z in 𝓝 p, z ∈ chartCircle (c i) (r i) →
        z ∈ diskRegion c r i ∩ diskRegion c r j) := by
  let K := diskRegion c r
  by_cases hthird : ∃ l : Fin m, p ∈ K l ∧ l ≠ i ∧ l ≠ j
  · obtain ⟨l, hl, hli, hlj⟩ := hthird
    have sides (a b d : Fin m) (hab : a < b) (hbd : b < d)
        (ha : p ∈ K a) (hb : p ∈ K b) (hd : p ∈ K d) :=
      diskRegion_triple_sides hr ht hc hab hbd ha hb hd
        (diskRegion_triple_only htr hab hbd ha hb hd) (hcross a b hab)
    left
    rcases lt_or_gt_of_ne hli with hlt | hgt
    · obtain ⟨σ, hσ, _, _, he⟩ := sides l i j hlt hij hl hp.1 hp.2
      exact ⟨⟨l, i, j, hlt, hij, hl, hp.1, hp.2⟩, σ, hσ, he⟩
    · rcases lt_or_gt_of_ne hlj with hlt' | hgt'
      · obtain ⟨σ, hσ, _, he, _⟩ := sides i l j hgt hlt' hp.1 hl hp.2
        have hneg : -σ = 1 ∨ -σ = -1 := by
          rcases hσ with h | h
          · rw [h]; exact Or.inr rfl
          · rw [h, neg_neg]; exact Or.inl rfl
        exact ⟨⟨i, l, j, hgt, hlt', hp.1, hl, hp.2⟩, -σ, hneg, he⟩
      · obtain ⟨σ, hσ, he, _, _⟩ := sides i j l hij hgt' hp.1 hp.2 hl
        exact ⟨⟨i, j, l, hij, hgt', hp.1, hp.2, hl⟩, σ, hσ, he⟩
  · have htwo (l : Fin m) (hl : p ∈ K l) : l = i ∨ l = j := by
      by_cases hli : l = i
      · exact Or.inl hli
      · right
        by_contra hlj
        exact hthird ⟨l, hl, hli, hlj⟩
    have hn : p ∉ regionTriplePoints K := by
      rintro ⟨a, b, d, hab, hbd, ha, hb, hd⟩
      have hia : i ≤ a := by
        rcases htwo a ha with h | h
        · exact h.ge
        · exact hij.le.trans h.ge
      have hdj : d ≤ j := by
        rcases htwo d hd with h | h
        · exact h.le.trans hij.le
        · exact h.le
      rcases htwo b hb with h | h
      · exact (not_le.mpr hab) (h.le.trans hia)
      · exact (not_le.mpr hbd) (hdj.trans h.ge)
    have hin : p ∈ interior (chartDisk (c j) (r j)) := by
      obtain ⟨l, hl, hl'⟩ := diskRegion_interior_cover hc p
      rcases htwo l hl with h | h
      · subst l
        exact (chartCircle_not_interior (hr i)
          (diskRegion_overlap_circle hij hp.1 hp.2) hl').elim
      · subst l
        exact hl'
    have hg := diskRegion_pair_germ (k := j) ht hij (hr i) hp.2
      (fun l _ hl => htwo l hl)
    have hnear : ∀ᶠ z in 𝓝 p, z ∈ chartDisk (c j) (r j) :=
      mem_interior_iff_mem_nhds.mp hin
    right
    refine ⟨hn, ?_⟩
    filter_upwards [hg, hnear] with z hz hz'
    intro hcircle
    exact (hz hcircle).mpr ⟨hz', fun h => (lt_irrefl j h).elim⟩

theorem diskRegion_paired_vertices [T2Space X]
    (hr : ∀ l, 0 < r l)
    (ht : ∀ l, Metric.closedBall (chartAt ℂ (c l) (c l)) (r l) ⊆
      (chartAt ℂ (c l)).target)
    (hc : ∀ p : X, ∃ l, p ∈ interior (chartDisk (c l) (r l)))
    (hcross : ∀ i j, i < j → OrientedCircleCrossings (c i) (r i) (c j) (r j))
    (htr : ∀ i j k, i < j → j < k → ∀ p : X,
      p ∈ chartCircle (c i) (r i) → p ∈ chartCircle (c j) (r j) →
      p ∉ chartCircle (c k) (r k))
    {i j : Fin m} {p : X} (hij : i < j)
    (hp : p ∈ diskRegion c r i ∩ diskRegion c r j)
    (hv : p ∈ regionTriplePoints (diskRegion c r)) :
    ∃ (σ : ℝ) (q : X) (B : Set X),
      (σ = 1 ∨ σ = -1) ∧ q ≠ p ∧ q ∈ regionTriplePoints (diskRegion c r) ∧
      CircleEnd (c i) (r i) (diskRegion c r i ∩ diskRegion c r j) p σ ∧
      CircleEnd (c i) (r i) (diskRegion c r i ∩ diskRegion c r j) q (-σ) ∧
      p ∈ B ∧ q ∈ B ∧ B ⊆ diskRegion c r i ∩ diskRegion c r j ∧
      IsPreconnected B ∧ IsClosed B ∧
      (∀ z ∈ B, ∀ᶠ w in 𝓝 z,
        w ∈ diskRegion c r i ∩ diskRegion c r j → w ∈ B) ∧
      (∀ z ∈ B, z ∈ regionTriplePoints (diskRegion c r) → z = p ∨ z = q) ∧
      ∀ z ∈ B, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
        CircleEnd (c i) (r i) (diskRegion c r i ∩ diskRegion c r j) z τ →
        (z = p ∧ τ = σ) ∨ (z = q ∧ τ = -σ) := by
  let K := diskRegion c r i ∩ diskRegion c r j
  have hK : IsClosed K := (diskRegion_isClosed c r i (ht i)).inter
    (diskRegion_isClosed c r j (ht j))
  have hsub : K ⊆ chartCircle (c i) (r i) := by
    intro z hz
    exact diskRegion_overlap_circle hij hz.1 hz.2
  have hcases (z : X) (hz : z ∈ K) :=
    diskRegion_pair_cases hr ht hc hcross htr hij hz
  have hbd (z : X) (hz : z ∈ K) :
      (∀ᶠ w in 𝓝 z, w ∈ chartCircle (c i) (r i) → w ∈ K) ∨
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ CircleEnd (c i) (r i) K z τ := by
    rcases hcases z hz with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have hend (z : X) (hz : z ∈ K)
      (hzv : z ∈ regionTriplePoints (diskRegion c r)) :
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ CircleEnd (c i) (r i) K z τ := by
    rcases hcases z hz with h | h
    · exact h.2
    · exact (h.1 hzv).elim
  obtain ⟨σ, hσ, he⟩ := hend p hp hv
  obtain ⟨q, hne, heq, B, hpB, hqB, hBK, hconn, hclosed, hopen, honly⟩ :=
    exists_paired_circle_end (hr i) (ht i) hK hsub hbd hσ he
  have hneg : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with h | h
    · rw [h]; exact Or.inr rfl
    · rw [h, neg_neg]; exact Or.inl rfl
  have hqv : q ∈ regionTriplePoints (diskRegion c r) := by
    rcases hcases q heq.1 with h | h
    · exact h.1
    · exact (circleEnd_not_relative_interior (hr i) (ht i)
        (hsub heq.1) hneg heq h.2).elim
  refine ⟨σ, q, B, hσ, hne, hqv, he, heq, hpB, hqB, hBK, hconn,
    hclosed, hopen, ?_, honly⟩
  intro z hz hzv
  obtain ⟨τ, hτ, hez⟩ := hend z (hBK hz) hzv
  rcases honly z hz τ hτ hez with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
