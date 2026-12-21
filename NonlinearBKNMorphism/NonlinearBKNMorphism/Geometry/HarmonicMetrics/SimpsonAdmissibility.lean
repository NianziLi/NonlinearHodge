import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryFiberCoordinates
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, the construction preceding Definition 1.13,
Proposition 1.12 and the definitions of adaptedness and conjugation.

We prove equivalence between smooth local real-form projections and the
geometric domain consisting of a pure unitary Chern lift with adapted
Higgs field. This separates applicability from the curvature equation.
-/

noncomputable section

set_option maxHeartbeats 2700000

open scoped Manifold ContDiff Topology
open Filter
open NonlinearHodge.PaperGeometry (ComplexManifold)

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise

universe u

variable {S X Y : ComplexManifold.{u}}
variable {D : FlatBundle S X Y} {m : ModelForm Y} {g : FiberForm D}

/-- A smooth real-symmetry-valued one-form in a unitary chart. Smoothness
is tested on holomorphic coordinate directions in the actual finite-rank
symmetry coordinates. The families used below are real-linear in the
base direction. -/
def isKForm (a : UnitaryAtlas D m g) (t : Frame S X Y D.proj)
    (U : Along D) : Prop :=
  letI : NormedSpace ℝ S.model := realModel S
  (∀ s ∈ t.base, ∀ v : S.model, U s v ∈ transported D a.basis t s) ∧
  ∀ s ∈ t.base, ∀ v : S.model,
    ∃ c : S.model → Parameters a.rank,
      ContDiffAt ℝ ∞ c (chartAt S.model s s) ∧
      ∀ q ∈ t.base, q ∈ (chartAt S.model s).source →
        U q (extendDirection S s v q) =
          basisAt D a.basis t q (c (chartAt S.model s q))

section Forms

variable {a : UnitaryAtlas D m g} {t : Frame S X Y D.proj} {U V : Along D}

theorem isKForm.congr (h : isKForm a t U)
    (he : ∀ s ∈ t.base, ∀ v : S.model, U s v = V s v) : isKForm a t V := by
  constructor
  · intro s hs v
    rw [← he s hs v]
    exact h.1 s hs v
  · intro s hs v
    obtain ⟨c, hc, ec⟩ := h.2 s hs v
    refine ⟨c, hc, ?_⟩
    intro q hq hq'
    rw [← he q hq]
    exact ec q hq hq'

theorem isKForm.add (hU : isKForm a t U) (hV : isKForm a t V) :
    isKForm a t (fun s v => U s v + V s v) := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  constructor
  · intro s hs v
    exact (transported D a.basis t s).add_mem (hU.1 s hs v) (hV.1 s hs v)
  · intro s hs v
    obtain ⟨c, hc, ec⟩ := hU.2 s hs v
    obtain ⟨d, hd, ed⟩ := hV.2 s hs v
    refine ⟨fun z => c z + d z, hc.add hd, ?_⟩
    intro q hq hq'
    dsimp only
    rw [ec q hq hq', ed q hq hq', map_add]

theorem isKForm.sub (hU : isKForm a t U) (hV : isKForm a t V) :
    isKForm a t (fun s v => U s v - V s v) := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  constructor
  · intro s hs v
    exact (transported D a.basis t s).sub_mem (hU.1 s hs v) (hV.1 s hs v)
  · intro s hs v
    obtain ⟨c, hc, ec⟩ := hU.2 s hs v
    obtain ⟨d, hd, ed⟩ := hV.2 s hs v
    refine ⟨fun z => c z - d z, hc.sub hd, ?_⟩
    intro q hq hq'
    dsimp only
    rw [ec q hq hq', ed q hq hq', map_sub]

theorem isKForm.rotated (h : isKForm a t U) :
    isKForm a t (fun s v => U s (Complex.I • v)) := by
  constructor
  · intro s hs v
    exact h.1 s hs (Complex.I • v)
  · intro s hs v
    obtain ⟨c, hc, ec⟩ := h.2 s hs (Complex.I • v)
    refine ⟨c, hc, ?_⟩
    intro q hq hq'
    have hi : extendDirection S s (Complex.I • v) q =
        Complex.I • extendDirection S s v q := by
      let e := chartAt S.model s
      exact (mfderiv 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) e.symm (e q)).map_smul Complex.I v
    dsimp only
    rw [← hi]
    exact ec q hq hq'

end Forms

/-- Write the difference of the flat and frame lifts as r + i b. -/
def imaginaryAt (a : UnitaryAtlas D m g) (t : Frame S X Y D.proj)
    (s : S.carrier) (v : S.model) (W : Fiber D s → X.model) : Prop :=
  W ∈ transported D a.basis t s ∧
  flatLift D s v - frameLift D t s v - Complex.I • W ∈ transported D a.basis t s

def realRemainder (F : FlatBundle S X Y) (t : Frame S X Y F.proj)
    (b : Coefficient S X) : Along F :=
  fun s v => flatLift F s v - frameLift F t s v - Complex.I • fiberValue F b s v

def inUnitaryChart (a : UnitaryAtlas D m g) (t : Frame S X Y D.proj)
    (b : Coefficient S X) : Prop :=
  isKForm a t (fiberValue D b) ∧ isKForm a t (realRemainder D t b)

def projects (a : UnitaryAtlas D m g) (b : Coefficient S X) : Prop :=
  ∀ t ∈ a.frames, inUnitaryChart a t b

def locallyDefined (a : UnitaryAtlas D m g) : Prop :=
  ∀ t ∈ a.frames, ∃ b : Coefficient S X, inUnitaryChart a t b

theorem imaginary_of_local {a : UnitaryAtlas D m g} {t : Frame S X Y D.proj}
    {b : Coefficient S X} (hb : inUnitaryChart a t b)
    (s : S.carrier) (hs : s ∈ t.base) (v : S.model) :
    imaginaryAt a t s v (fiberValue D b s v) :=
  ⟨hb.1.1 s hs v, hb.2.1 s hs v⟩

theorem imaginary_unique (a : UnitaryAtlas D m g)
    {t : Frame S X Y D.proj} (ht : t ∈ a.frames)
    {s : S.carrier} (hs : s ∈ t.base) {v : S.model}
    {P Q : Fiber D s → X.model}
    (hp : imaginaryAt a t s v P) (hq : imaginaryAt a t s v Q) : P = Q := by
  apply sub_eq_zero.mp
  refine totallyReal a ht hs _ ((transported D a.basis t s).sub_mem hp.1 hq.1) ?_
  have he : Complex.I • (P - Q) =
      (flatLift D s v - frameLift D t s v - Complex.I • Q) -
      (flatLift D s v - frameLift D t s v - Complex.I • P) := by
    rw [smul_sub]
    abel
  rw [he]
  exact (transported D a.basis t s).sub_mem hq.2 hp.2

theorem imaginary_transfer (a : UnitaryAtlas D m g)
    {t r : Frame S X Y D.proj} (ht : t ∈ a.frames) (hr : r ∈ a.frames)
    {s : S.carrier} (hs : s ∈ t.base) (hs' : s ∈ r.base)
    {v : S.model} {W : Fiber D s → X.model}
    (h : imaginaryAt a t s v W) : imaginaryAt a r s v W := by
  unfold imaginaryAt at h ⊢
  rw [stable a ht hr hs hs'] at h
  refine ⟨h.1, ?_⟩
  have he : flatLift D s v - frameLift D r s v - Complex.I • W =
      (flatLift D s v - frameLift D t s v - Complex.I • W) +
      (frameLift D t s v - frameLift D r s v) := by abel
  rw [he]
  exact (transported D a.basis r s).add_mem h.2 (a.velocities t ht r hr s hs hs' v)

theorem projection_unique (a : UnitaryAtlas D m g) {b c : Coefficient S X}
    (hb : projects a b) (hc : projects a c) : b = c := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  funext x
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨t, ht, hs⟩ := a.cover (D.proj x)
  have he := imaginary_unique a ht hs (imaginary_of_local (hb t ht) _ hs v)
    (imaginary_of_local (hc t ht) _ hs v)
  exact congrFun he ⟨x, rfl⟩

/-- Local representatives agree on a neighborhood in the total space.
This also gives equality of the derivatives entering the curvature. -/
theorem local_agreement (a : UnitaryAtlas D m g)
    {t : Frame S X Y D.proj} (ht : t ∈ a.frames) {b c : Coefficient S X}
    (hb : inUnitaryChart a t b) (hc : inUnitaryChart a t c)
    {x : X.carrier} (hx : D.proj x ∈ t.base) : b =ᶠ[𝓝 x] c := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  filter_upwards [t.map.open_source.mem_nhds ((t.source_iff x).mpr hx)] with y hy
  apply ContinuousLinearMap.ext
  intro v
  have hs := (t.source_iff y).mp hy
  have he := imaginary_unique a ht hs (imaginary_of_local hb _ hs v)
    (imaginary_of_local hc _ hs v)
  exact congrFun he ⟨y, rfl⟩

/-- The imaginary projections glue. Agreement on each entire domain
transfers both smooth real coefficient functions to the glued section. -/
theorem glue (a : UnitaryAtlas D m g) (hl : locallyDefined a) :
    ∃! b : Coefficient S X, projects a b := by
  have hex : ∀ s : S.carrier, ∃ b : Coefficient S X,
      ∃ t ∈ a.frames, s ∈ t.base ∧ inUnitaryChart a t b := by
    intro s
    obtain ⟨t, ht, hs⟩ := a.cover s
    obtain ⟨b, hb⟩ := hl t ht
    exact ⟨b, t, ht, hs, hb⟩
  let selected : S.carrier → Coefficient S X := fun s => Classical.choose (hex s)
  have spec (s : S.carrier) :
      ∃ t ∈ a.frames, s ∈ t.base ∧ inUnitaryChart a t (selected s) :=
    Classical.choose_spec (hex s)
  let b : Coefficient S X := fun x => selected (D.proj x) x
  have agree (t : Frame S X Y D.proj) (ht : t ∈ a.frames)
      (c : Coefficient S X) (hc : inUnitaryChart a t c)
      (s : S.carrier) (hs : s ∈ t.base) (v : S.model) :
      fiberValue D b s v = fiberValue D c s v := by
    obtain ⟨r, hr, hs', hgr⟩ := spec s
    have he := imaginary_unique a ht hs
      (imaginary_transfer a hr ht hs' hs (imaginary_of_local hgr s hs' v))
      (imaginary_of_local hc s hs v)
    funext x
    change selected (D.proj x.val) x.val v = c x.val v
    rw [x.property]
    exact congrFun he x
  have hb : projects a b := by
    intro t ht
    obtain ⟨c, hc⟩ := hl t ht
    refine ⟨isKForm.congr hc.1 ?_, isKForm.congr hc.2 ?_⟩
    · intro s hs v
      exact (agree t ht c hc s hs v).symm
    · intro s hs v
      unfold realRemainder
      rw [agree t ht c hc s hs v]
  exact ⟨b, hb, fun c hc => projection_unique a hc hb⟩

/-- Multiplication by i on the underlying real tangent space. -/
def complexOperator (P : ComplexManifold.{u}) :
    letI : NormedSpace ℝ P.model := realModel P
    P.model →L[ℝ] P.model :=
  letI : NormedSpace ℝ P.model := realModel P
  letI : IsScalarTower ℝ ℂ P.model := realTower P
  (Complex.I • ContinuousLinearMap.id ℂ P.model).restrictScalars ℝ

def rotate (b : Coefficient S X) : Coefficient S X :=
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  fun x => (b x).comp (complexOperator S)

/-- If A = r + i b, the real unitary coefficient is r(v) − b(iv).
Its difference from the flat lift is b(iv) + i b(v). -/
def chernLift (F : FlatBundle S X Y) (b : Coefficient S X) : Coefficient S X :=
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  letI : IsScalarTower ℝ ℂ S.model := realTower S
  letI : IsScalarTower ℝ ℂ X.model := realTower X
  fun x => (F.horizontal x).restrictScalars ℝ -
    (rotate b x + (complexOperator X).comp (b x))

theorem chernLift_apply (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) :
    chernLift F b x v = F.horizontal x v -
      (b x (Complex.I • v) + Complex.I • b x v) := rfl

theorem lift_difference (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) :
    F.horizontal x v - chernLift F b x v =
      b x (Complex.I • v) + Complex.I • b x v := by
  rw [chernLift_apply]
  abel

theorem same_dolbeault (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) :
    F.horizontal x (Complex.I • v) - chernLift F b x (Complex.I • v) =
      Complex.I • (F.horizontal x v - chernLift F b x v) := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  rw [lift_difference, lift_difference, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_neg, smul_add, smul_smul, Complex.I_mul_I,
    neg_one_smul, add_comm]

def frameCoefficient (F : FlatBundle S X Y) (t : Frame S X Y F.proj)
    (c : Coefficient S X) : Along F :=
  fun s v => fiberValue F c s v - frameLift F t s v

/-- The Chern conditions on a real lift. It splits the tangent projection,
its difference from the flat lift has type (1,0), and its coefficients
in every chosen unitary frame are smooth real infinitesimal isometries. -/
def IsChern (a : UnitaryAtlas D m g) (c : Coefficient S X) : Prop :=
  (∀ x v, dProj D x (c x v) = v) ∧
  (∀ x v, D.horizontal x (Complex.I • v) - c x (Complex.I • v) =
    Complex.I • (D.horizontal x v - c x v)) ∧
  ∀ t ∈ a.frames, isKForm a t (frameCoefficient D t c)

/-- The smooth vector bundle clause of Li–Sheng's definition of
adaptedness (L1870), using the same real spaces as prescribed at L1891.
The transported bases are local frames by `basisAt_unique` and `stable`.
Smoothness of their transition matrices is tested on each fixed vector.
In finite dimension, evaluations of fields followed by real linear
functionals separate the fields and hence span the dual. Thus finitely
many such evaluations recover the coordinates of a transported field.
The transition matrices can be extended by the identity off the overlap
since smoothness is tested at interior points of the overlap. -/
def SmoothRealForm (a : UnitaryAtlas D m g) : Prop :=
  ∀ t ∈ a.frames, ∀ r ∈ a.frames, smoothChanges D a.basis t r

/-- Adaptedness to the same smooth real form, expressed by the real and
imaginary parts of twice the Higgs field. Multiplication by two leaves
membership in its complexification unchanged. -/
def ThetaAdapted (a : UnitaryAtlas D m g) (c : Coefficient S X) : Prop :=
  SmoothRealForm a ∧
    ∃ r b : Coefficient S X,
      (∀ x v, D.horizontal x v - c x v = r x v + Complex.I • b x v) ∧
      ∀ t ∈ a.frames, isKForm a t (fiberValue D r) ∧ isKForm a t (fiberValue D b)

/-- Domain of the preceding Chern and conjugation construction. -/
def Applicable (a : UnitaryAtlas D m g) : Prop :=
  ∃ c : Coefficient S X, IsChern a c ∧ ThetaAdapted a c

/-- The Chern conditions give the local Dolbeault input of Proposition
1.12. The displayed sum is twice the antilinear part of the difference
between the original and unitary frame lifts. -/
theorem chern_dolbeault_input (a : UnitaryAtlas D m g) {c : Coefficient S X}
    (hc : IsChern a c) {t : Frame S X Y D.proj} (ht : t ∈ a.frames) :
    ∃ R J : Along D, isKForm a t R ∧ isKForm a t J ∧
      ∀ s ∈ t.base, ∀ v : S.model,
        (flatLift D s v - frameLift D t s v) +
          Complex.I • (flatLift D s (Complex.I • v) - frameLift D t s (Complex.I • v)) =
          R s v + Complex.I • J s v := by
  let R := frameCoefficient D t c
  have hR : isKForm a t R := hc.2.2 t ht
  refine ⟨R, fun s v => R s (Complex.I • v), hR, isKForm.rotated hR, ?_⟩
  intro s _ v
  funext x
  change D.horizontal x.val v - frameLift D t s v x +
      Complex.I • (D.horizontal x.val (Complex.I • v) - frameLift D t s (Complex.I • v) x) =
    c x.val v - frameLift D t s v x +
      Complex.I • (c x.val (Complex.I • v) - frameLift D t s (Complex.I • v) x)
  calc
    _ = (c x.val v - frameLift D t s v x +
          Complex.I • (c x.val (Complex.I • v) - frameLift D t s (Complex.I • v) x)) +
        ((D.horizontal x.val v - c x.val v) +
          Complex.I • (D.horizontal x.val (Complex.I • v) - c x.val (Complex.I • v))) := by
      simp only [smul_sub]
      abel
    _ = _ := by
      rw [hc.2.1 x.val v, smul_smul, Complex.I_mul_I, neg_one_smul,
        add_neg_cancel, add_zero]

theorem projects_vertical (a : UnitaryAtlas D m g) {b : Coefficient S X}
    (hb : projects a b) (x : X.carrier) (v : S.model) : dProj D x (b x v) = 0 := by
  obtain ⟨t, ht, hs⟩ := a.cover (D.proj x)
  obtain ⟨p, hp⟩ := (hb t ht).1.1 (D.proj x) hs v
  have he := pushField_vertical (a.unitary t ht) hs (a.basis p)
    (⟨x, rfl⟩ : Fiber D (D.proj x))
  change dProj D x (basisAt D a.basis t (D.proj x) p ⟨x, rfl⟩) = 0 at he
  rw [hp] at he
  exact he

theorem projects_chern (a : UnitaryAtlas D m g) {b : Coefficient S X}
    (hb : projects a b) : IsChern a (chernLift D b) := by
  refine ⟨?_, same_dolbeault D b, ?_⟩
  · intro x v
    have hs : dProj D x (D.horizontal x v) = v := D.splitting x v
    rw [chernLift_apply, map_sub, hs, map_add, (dProj D x).map_smul,
      projects_vertical a hb x (Complex.I • v), projects_vertical a hb x v,
      smul_zero, add_zero, sub_zero]
  · intro t ht
    refine isKForm.congr (isKForm.sub (hb t ht).2
      (isKForm.rotated (hb t ht).1)) ?_
    intro s _ v
    funext x
    change (D.horizontal x.val v - frameLift D t s v x - Complex.I • b x.val v) -
      b x.val (Complex.I • v) = chernLift D b x.val v - frameLift D t s v x
    rw [chernLift_apply]
    abel

theorem projects_adapted (a : UnitaryAtlas D m g) {b : Coefficient S X}
    (hsmooth : SmoothRealForm a) (hb : projects a b) :
    ThetaAdapted a (chernLift D b) := by
  refine ⟨hsmooth, rotate b, b, ?_, ?_⟩
  · intro x v
    exact lift_difference D b x v
  · intro t ht
    exact ⟨isKForm.rotated (hb t ht).1, (hb t ht).1⟩

theorem projects_of_adapted (a : UnitaryAtlas D m g) {c : Coefficient S X}
    (hc : IsChern a c) (ha : ThetaAdapted a c) :
    ∃ b : Coefficient S X, projects a b := by
  obtain ⟨r, b, he, hu⟩ := ha.2
  refine ⟨b, ?_⟩
  intro t ht
  refine ⟨(hu t ht).2, isKForm.congr
    (isKForm.add (hc.2.2 t ht) (hu t ht).1) ?_⟩
  intro s _ v
  funext x
  change c x.val v - frameLift D t s v x + r x.val v =
    D.horizontal x.val v - frameLift D t s v x - Complex.I • b x.val v
  calc
    _ = c x.val v - frameLift D t s v x +
        (r x.val v + Complex.I • b x.val v) - Complex.I • b x.val v := by abel
    _ = _ := by
      rw [← he x.val v]
      abel

/-- Uniqueness for the fixed atlas follows from purity and total reality. -/
theorem chern_unique (a : UnitaryAtlas D m g) {c d : Coefficient S X}
    (hc : IsChern a c) (hd : IsChern a d) : c = d := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  funext x
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨t, ht, hs⟩ := a.cover (D.proj x)
  let s := D.proj x
  let W (u : S.model) := fiberValue D c s u - fiberValue D d s u
  have hW (u : S.model) : W u ∈ transported D a.basis t s := by
    have he : W u = frameCoefficient D t c s u - frameCoefficient D t d s u := by
      change fiberValue D c s u - fiberValue D d s u =
        (fiberValue D c s u - frameLift D t s u) -
        (fiberValue D d s u - frameLift D t s u)
      abel
    rw [he]
    exact (transported D a.basis t s).sub_mem ((hc.2.2 t ht).1 s hs u)
      ((hd.2.2 t ht).1 s hs u)
  have hi : Complex.I • W v = W (Complex.I • v) := by
    funext p
    change Complex.I • (c p.val v - d p.val v) =
      c p.val (Complex.I • v) - d p.val (Complex.I • v)
    have he : c p.val v - d p.val v =
        (D.horizontal p.val v - d p.val v) - (D.horizontal p.val v - c p.val v) := by abel
    rw [he, smul_sub, ← hd.2.1 p.val v, ← hc.2.1 p.val v]
    abel
  have hz := totallyReal a ht hs (W v) (hW v) (by
    rw [hi]
    exact hW (Complex.I • v))
  apply sub_eq_zero.mp
  exact congrFun hz ⟨x, rfl⟩

/-- Both directions of the applicability test. The smooth real bundle
and local projections are equivalent to existence of the Chern lift
with adapted Higgs field. The gluing argument itself uses just the two
pointwise compatibility conditions of Definition 4.11. -/
theorem locallyDefined_iff (a : UnitaryAtlas D m g) :
    (SmoothRealForm a ∧ locallyDefined a) ↔ Applicable a := by
  constructor
  · rintro ⟨hsmooth, hl⟩
    obtain ⟨b, hb, _⟩ := glue a hl
    exact ⟨chernLift D b, projects_chern a hb, projects_adapted a hsmooth hb⟩
  · rintro ⟨c, hc, ha⟩
    obtain ⟨b, hb⟩ := projects_of_adapted a hc ha
    exact ⟨ha.1, fun t ht => ⟨b, hb t ht⟩⟩

/-- A zero real form cannot support the construction where the flat and
frame lifts differ. Such data lie outside the domain of harmonicity. -/
theorem trivial_space_obstruction (a : UnitaryAtlas D m g)
    {t : Frame S X Y D.proj} (ht : t ∈ a.frames)
    {s : S.carrier} (hs : s ∈ t.base) (v : S.model)
    (hzero : ∀ W : Fiber D s → X.model, W ∈ transported D a.basis t s → W = 0)
    (hne : flatLift D s v ≠ frameLift D t s v) : ¬ Applicable a := by
  intro h
  obtain ⟨b, hb⟩ := ((locallyDefined_iff a).mpr h).2 t ht
  have hb0 := hzero _ (hb.1.1 s hs v)
  have hr0 := hzero _ (hb.2.1 s hs v)
  unfold realRemainder at hr0
  rw [hb0, smul_zero, sub_zero] at hr0
  exact hne (sub_eq_zero.mp hr0)

def simpsonCoefficient (a : UnitaryAtlas D m g) (h : Applicable a) : Coefficient S X :=
  Classical.choose (glue a ((locallyDefined_iff a).mpr h).2).exists

theorem simpsonCoefficient_projects (a : UnitaryAtlas D m g) (h : Applicable a) :
    projects a (simpsonCoefficient a h) :=
  Classical.choose_spec (glue a ((locallyDefined_iff a).mpr h).2).exists

theorem calculated_chern (a : UnitaryAtlas D m g) (h : Applicable a)
    {c : Coefficient S X} (hc : IsChern a c) :
    chernLift D (simpsonCoefficient a h) = c :=
  chern_unique a (projects_chern a (simpsonCoefficient_projects a h)) hc

end ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise

end
