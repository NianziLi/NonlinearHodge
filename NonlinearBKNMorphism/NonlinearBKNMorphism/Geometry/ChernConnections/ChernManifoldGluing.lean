import NonlinearBKNMorphism.Geometry.ChernConnections.ChernManifoldTransition

/-! # Gluing the real Chern lift in full-fiber trivializations -/

noncomputable section

open Complex Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

variable {X S Y E B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S} {K : Submodule ℝ (Y → V)}

open ComplexConnections

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)

/-- A full-fiber smooth product trivialization of the real bundle over an
open set of the original base. -/
structure FullUnitaryFrame (f : X → S) where
  map : OpenPartialHomeomorph X (S × Y)
  base : Set S
  source_iff : ∀ x, x ∈ map.source ↔ f x ∈ base
  target_iff : ∀ p : S × Y, p ∈ map.target ↔ p.1 ∈ base
  over : ∀ x ∈ map.source, (map x).1 = f x
  smooth : ContMDiffOn IX IP ∞ map map.source
  inverse_smooth : ContMDiffOn IP IX ∞ map.symm map.target

variable {A C : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f} {x : X}

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem FullUnitaryFrame.differentiableAt
    (F : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f) {x : X} (hx : x ∈ F.map.source) :
    MDifferentiableAt IX IP F.map x :=
  (F.smooth.contMDiffAt (F.map.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem FullUnitaryFrame.inverse_differentiableAt
    (F : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f) {p : S × Y} (hp : p ∈ F.map.target) :
    MDifferentiableAt IP IX F.map.symm p :=
  (F.inverse_smooth.contMDiffAt (F.map.open_target.mem_nhds hp)).mdifferentiableAt (by simp)

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem FullUnitaryFrame.deriv_inverse_left
    (F : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f) {x : X} (hx : x ∈ F.map.source) (u : E) :
    mfderiv IP IX F.map.symm (F.map x) (mfderiv IX IP F.map x u) = u := by
  have eq : F.map.symm ∘ F.map =ᶠ[𝓝 x] id := by
    filter_upwards [F.map.open_source.mem_nhds hx] with y hy
    exact F.map.left_inv hy
  have h := eq.mfderiv_eq (I := IX) (I' := IX)
  rw [mfderiv_comp x (F.inverse_differentiableAt (F.map.map_source hx)) (F.differentiableAt hx),
    mfderiv_id] at h
  exact congrArg (fun l : E →L[ℝ] E => l u) h

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem FullUnitaryFrame.deriv_inverse_right
    (F : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f) {x : X} (hx : x ∈ F.map.source) (u : B × V) :
    mfderiv IX IP F.map x (mfderiv IP IX F.map.symm (F.map x) u) = u := by
  have hx' := F.map.map_source hx
  have eq : F.map ∘ F.map.symm =ᶠ[𝓝 (F.map x)] id := by
    filter_upwards [F.map.open_target.mem_nhds hx'] with p hp
    exact F.map.right_inv hp
  have h := eq.mfderiv_eq (I := IP) (I' := IP)
  rw [mfderiv_comp (F.map x) (F.differentiableAt (F.map.map_target hx'))
    (F.inverse_differentiableAt hx'), F.map.left_inv hx, mfderiv_id] at h
  exact congrArg (fun l : (B × V) →L[ℝ] (B × V) => l u) h

/-- A family representing the actual change of frame, with the
compatibility assumptions from Definition 4.11 at the given base point. -/
structure CompatibleManifoldChange (K : Submodule ℝ (Y → V))
    (A C : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f) (s : S) where
  fiber : S → Y ≃ Y
  agrees : ∀ x ∈ A.map.source, ∀ _ : x ∈ C.map.source,
    (A.map x).2 = fiber (f x) (C.map x).2
  holomorphic : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (fiber s)
  push_mem : ∀ a : K, manifoldFiberPushforward (fiber s) a.val ∈ K
  log_mem : ∀ b : B, manifoldFiberRightLogDerivative fiber s b ∈ K

variable {s : S} (T : CompatibleManifoldChange K A C s)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ V] in
private theorem CompatibleManifoldChange.product_germ
    {x : X} (ha : x ∈ A.map.source) (hc : x ∈ C.map.source) :
    (fun p : S × Y => (p.1,T.fiber p.1 p.2)) =ᶠ[𝓝 (C.map x)] A.map ∘ C.map.symm := by
  have target := C.map.open_target.mem_nhds (C.map.map_source hc)
  have cont := C.map.continuousOn_symm.continuousAt target
  have pre : C.map.symm (C.map x) ∈ A.map.source := by
    rw [C.map.left_inv hc]
    exact ha
  filter_upwards [target, cont (A.map.open_source.mem_nhds pre)] with p hp hpA
  have hpC := C.map.map_target hp
  have b := C.over _ hpC
  rw [C.map.right_inv hp] at b
  have z := T.agrees _ hpA hpC
  rw [C.map.right_inv hp, ← b] at z
  change (p.1,T.fiber p.1 p.2) = A.map (C.map.symm p)
  exact Prod.ext (b.trans (A.over _ hpA).symm) z.symm

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ V] in
theorem CompatibleManifoldChange.product_differentiableAt
    {x : X} (ha : x ∈ A.map.source) (hc : x ∈ C.map.source) :
    MDifferentiableAt IP IP (fun p : S × Y => (p.1,T.fiber p.1 p.2)) (C.map x) := by
  have h₁ : MDifferentiableAt IX IP A.map (C.map.symm (C.map x)) := by
    rw [C.map.left_inv hc]
    exact A.differentiableAt ha
  exact (h₁.comp _ (C.inverse_differentiableAt (C.map.map_source hc))).congr_of_eventuallyEq
    (T.product_germ ha hc)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ V] in
theorem CompatibleManifoldChange.deriv_comp
    {x : X} (ha : x ∈ A.map.source) (hc : x ∈ C.map.source) (u : E) :
    mfderiv IP IP (fun p : S × Y => (p.1,T.fiber p.1 p.2)) (C.map x)
      (mfderiv IX IP C.map x u) = mfderiv IX IP A.map x u := by
  have h : (fun p : S × Y => (p.1,T.fiber p.1 p.2)) ∘ C.map =ᶠ[𝓝 x] A.map := by
    filter_upwards [A.map.open_source.mem_nhds ha, C.map.open_source.mem_nhds hc] with y hyA hyC
    change ((C.map y).1,T.fiber (C.map y).1 (C.map y).2) = A.map y
    rw [C.over y hyC]
    exact Prod.ext (A.over y hyA).symm (T.agrees y hyA hyC).symm
  have e := h.mfderiv_eq (I := IX) (I' := IP)
  rw [mfderiv_comp x (T.product_differentiableAt ha hc) (C.differentiableAt hc)] at e
  exact congrArg (fun l : E →L[ℝ] (B × V) => l u) e

/-- The quotient graph of the given global operator, expressed on a
full-fiber product chart. -/
def FullUnitaryFrame.RepresentsGraph (F : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f)
    (D : S → B → ComplexSpan K) (Γ : X → Set (E × E)) : Prop :=
  ∀ x ∈ F.map.source, ∀ a b : E, (a,b) ∈ Γ x ↔
    (mfderiv IX IP F.map x a, mfderiv IX IP F.map x b) ∈
      productDolbeaultGraphAt (D (f x)) (F.map x).2

variable (direct : ∀ a : K, I • a.val ∈ K → a = 0)

/-- Pull back the conjugate-pair Chern coefficient through the actual
inverse product frame. -/
def FullUnitaryFrame.localChern (F : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f)
    (D : S → B → ComplexSpan K) (x : X) (b : B) : E :=
  mfderiv IP IX F.map.symm (F.map x)
    (b, ((conjugate K direct (D (f x) b)).val + (D (f x) b).val) (F.map x).2)

/-- The local Chern lifts in two compatible full-fiber frames agree
on the original total-space tangent. -/
theorem FullUnitaryFrame.localChern_eq
    (ha : x ∈ A.map.source) (hc : x ∈ C.map.source)
    (T : CompatibleManifoldChange K A C (f x))
    {DA DC : S → B → ComplexSpan K} {Γ : X → Set (E × E)}
    (repA : A.RepresentsGraph DA Γ) (repC : C.RepresentsGraph DC Γ) (b : B) :
    A.localChern direct DA x b = C.localChern direct DC x b := by
  let p := C.map x
  let y : Y → X := fun z => C.map.symm (f x,z)
  have ht (z : Y) : (f x,z) ∈ C.map.target :=
    (C.target_iff _).mpr ((C.source_iff _).mp hc)
  have hC (z : Y) : y z ∈ C.map.source := C.map.map_target (ht z)
  have chartC (z : Y) : C.map (y z) = (f x,z) := C.map.right_inv (ht z)
  have hy (z : Y) : f (y z) = f x := ((C.over _ (hC z)).symm.trans (congrArg Prod.fst (chartC z)))
  have hA (z : Y) : y z ∈ A.map.source :=
    (A.source_iff _).mpr (hy z ▸ (A.source_iff _).mp ha)
  have chartA (z : Y) : (A.map (y z)).2 = T.fiber (f x) z := by
    have eq := T.agrees _ (hA z) (hC z)
    rw [hy z, chartC z] at eq
    exact eq
  have smooth (z : Y) : MDifferentiableAt IP IY (fun p : S × Y => T.fiber p.1 p.2) (f x,z) := by
    have h := T.product_differentiableAt (hA z) (hC z)
    rw [chartC z] at h
    exact mdifferentiableAt_snd.comp _ h
  have same (z : Y) (u v : B × V)
      (h : (u,v) ∈ productDolbeaultGraphAt (DC (f x)) z) :
      let d : (B × V) →L[ℝ] (B × V) := mfderiv IP IP
        (fun p : S × Y => (p.1,T.fiber p.1 p.2)) (f x,z)
      (d u,d v) ∈ productDolbeaultGraphAt (DA (f x)) (T.fiber (f x) z) := by
    let inv : (B × V) →L[ℝ] E := mfderiv IP IX C.map.symm (C.map (y z))
    have eqU : mfderiv IX IP C.map (y z) (inv u) = u := C.deriv_inverse_right (hC z) u
    have eqV : mfderiv IX IP C.map (y z) (inv v) = v := C.deriv_inverse_right (hC z) v
    have mem : (inv u,inv v) ∈ Γ (y z) := (repC _ (hC z) _ _).mpr (by
      change (mfderiv IX IP C.map (y z) (inv u), mfderiv IX IP C.map (y z) (inv v)) ∈ _
      rw [eqU, eqV, hy z, chartC z]
      exact h)
    have he := (repA _ (hA z) _ _).mp mem
    rw [← T.deriv_comp (hA z) (hC z), ← T.deriv_comp (hA z) (hC z),
      eqU, eqV, chartC z, hy z, chartA z] at he
    exact he
  have eq := manifoldFiber_chernTransition direct T.fiber (f x) smooth T.holomorphic T.push_mem
    T.log_mem (DA (f x)) (DC (f x)) same p.2 b
  have bp : p = (f x,p.2) := Prod.ext (C.over x hc) rfl
  rw [← bp] at eq
  have ap : (A.map x).2 = T.fiber (f x) p.2 := T.agrees x ha hc
  have left := A.deriv_inverse_right ha
    (b, ((conjugate K direct (DA (f x) b)).val + (DA (f x) b).val) (A.map x).2)
  have right := C.deriv_inverse_right hc
    (b, ((conjugate K direct (DC (f x) b)).val + (DC (f x) b).val) p.2)
  change (show E →L[ℝ] (B × V) from mfderiv IX IP A.map x) (A.localChern direct DA x b) = _ at left
  change (show E →L[ℝ] (B × V) from mfderiv IX IP C.map x) (C.localChern direct DC x b) = _ at right
  rw [← ap] at eq
  have inserted := congrArg (fun v : B × V =>
    mfderiv IP IP (fun p : S × Y => (p.1,T.fiber p.1 p.2)) p v) right
  have compare := (T.deriv_comp ha hc (C.localChern direct DC x b)).symm.trans
    (inserted.trans (eq.trans left.symm))
  have recoverA := A.deriv_inverse_left ha (A.localChern direct DA x b)
  have recoverC := A.deriv_inverse_left ha (C.localChern direct DC x b)
  rw [compare] at recoverC
  exact recoverA.symm.trans recoverC


omit [NormedSpace ℂ B] in
/-- The local lift is a right inverse to the differential of the
original bundle projection. -/
theorem FullUnitaryFrame.localChern_projects
    (F : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f)
    (D : S → B → ComplexSpan K) {x : X} (hx : x ∈ F.map.source) (b : B) :
    (show E →L[ℝ] B from mfderiv IX IS f x) (F.localChern direct D x b) = b := by
  have eq : f =ᶠ[𝓝 x] Prod.fst ∘ F.map := by
    filter_upwards [F.map.open_source.mem_nhds hx] with y hy
    exact (F.over y hy).symm
  have d := eq.mfderiv_eq (I := IX) (I' := IS)
  rw [mfderiv_comp x mdifferentiableAt_fst (F.differentiableAt hx), mfderiv_fst] at d
  have h := F.deriv_inverse_right hx
    (b, ((conjugate K direct (D (f x) b)).val + (D (f x) b).val) (F.map x).2)
  have hd := congrArg (fun L : E →L[ℝ] B => L (F.localChern direct D x b)) d
  exact hd.trans (congrArg Prod.fst h)

/-- A compatible atlas of full-fiber smooth frames representing one
global Dolbeault operator. -/
structure FullUnitaryAtlas (K : Submodule ℝ (Y → V)) (f : X → S)
    (Γ : X → Set (E × E)) (ι : Type*) where
  frame : ι → FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f
  covers : ∀ x, ∃ i, x ∈ (frame i).map.source
  operator : ι → S → Conj B →ₗ[ℂ] (Y → V)
  span_mem : ∀ i s b, operator i s b ∈ ComplexSpan K
  represents : ∀ i, (frame i).RepresentsGraph (fun s b => ⟨operator i s (toConj b),span_mem i s _⟩) Γ
  changes : ∀ i j x, x ∈ (frame i).map.source → x ∈ (frame j).map.source →
    Nonempty (CompatibleManifoldChange K (frame i) (frame j) (f x))

section Atlas

variable {Γ : X → Set (E × E)} {ι κ : Type*}
  (F : FullUnitaryAtlas (B := B) K f Γ ι)

/-- The vertical coefficient as an element of the complexified
infinitesimal symmetry space. -/
def FullUnitaryAtlas.coeff (i : ι) (s : S) (b : B) : ComplexSpan K :=
  ⟨F.operator i s (toConj b),F.span_mem i s _⟩

theorem FullUnitaryAtlas.coeff_add (i : ι) (s : S) (b c : B) :
    F.coeff i s (b + c) = F.coeff i s b + F.coeff i s c :=
  Subtype.ext ((F.operator i s).map_add (toConj b) (toConj c))

theorem FullUnitaryAtlas.coeff_smul (i : ι) (s : S) (c : ℂ) (b : B) :
    (F.coeff i s (c • b)).val = (star c) • (F.coeff i s b).val := by
  change F.operator i s (toConj (c • b)) = _
  rw [toConj_smul, map_smul]
  rfl

/-- The intrinsic real horizontal lift determined by the atlas. -/
def FullUnitaryAtlas.horizontal (x : X) (b : B) : E :=
  let i := (F.covers x).choose
  (F.frame i).localChern direct (F.coeff i) x b

theorem FullUnitaryAtlas.horizontal_eq (i : ι) {x : X} (hx : x ∈ (F.frame i).map.source) (b : B) :
    F.horizontal direct x b = (F.frame i).localChern direct (F.coeff i) x b := by
  let j := (F.covers x).choose
  have hj := (F.covers x).choose_spec
  exact FullUnitaryFrame.localChern_eq direct hj hx (F.changes j i x hj hx).some
    (F.represents j) (F.represents i) b

theorem FullUnitaryAtlas.horizontal_projects (x : X) (b : B) :
    (show E →L[ℝ] B from mfderiv IX IS f x) (F.horizontal direct x b) = b := by
  obtain ⟨i,hi⟩ := F.covers x
  have h := F.horizontal_eq direct i hi b
  exact (congrArg (fun u : E => mfderiv IX IS f x u) h).trans
    ((F.frame i).localChern_projects direct (F.coeff i) hi b)



/-- On each real tangent fiber the intrinsic lift is linear. -/
def FullUnitaryAtlas.horizontalLinear [IsScalarTower ℝ ℂ B] (x : X) : B →ₗ[ℝ] E where
  toFun := F.horizontal direct x
  map_add' b c := by
    obtain ⟨i,hi⟩ := F.covers x
    rw [F.horizontal_eq direct i hi, F.horizontal_eq direct i hi, F.horizontal_eq direct i hi]
    let U := F.frame i
    let L : (B × V) →L[ℝ] E := mfderiv IP IX U.map.symm (U.map x)
    let z := (U.map x).2
    let D := F.coeff i (f x)
    let A := conjugate K direct
    change L (b + c, ((A (D (b+c))).val + (D (b+c)).val) z) =
      L (b, ((A (D b)).val + (D b).val) z) + L (c, ((A (D c)).val + (D c).val) z)
    have h : D (b+c) = D b + D c := F.coeff_add i (f x) b c
    rw [← L.map_add, h, A.map_add]
    apply congrArg (fun v : B × V => L v)
    refine Prod.ext ?_ ?_
    · rfl
    change (((A (D b)).val + (A (D c)).val) z + ((D b).val + (D c).val) z) =
      ((A (D b)).val + (D b).val) z + ((A (D c)).val + (D c).val) z
    simp only [Pi.add_apply]
    abel
  map_smul' r b := by
    obtain ⟨i,hi⟩ := F.covers x
    rw [F.horizontal_eq direct i hi, F.horizontal_eq direct i hi]
    let U := F.frame i
    let L : (B × V) →L[ℝ] E := mfderiv IP IX U.map.symm (U.map x)
    let z := (U.map x).2
    let D := F.coeff i (f x)
    let A := conjugate K direct
    have h : D (r • b) = r • D b := by
      apply Subtype.ext
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r b]
      change (F.coeff i (f x) ((r : ℂ) • b)).val = r • (D b).val
      rw [F.coeff_smul, Complex.star_def, Complex.conj_ofReal]
      exact (IsScalarTower.algebraMap_smul ℂ r (D b).val)
    change L (r • b, ((A (D (r • b))).val + (D (r • b)).val) z) =
      r • L (b, ((A (D b)).val + (D b).val) z)
    rw [h, A.map_smul, ← L.map_smul]
    apply congrArg (fun v : B × V => L v)
    refine Prod.ext ?_ ?_
    · rfl
    change (r • (A (D b)).val + r • (D b).val) z = r • (((A (D b)).val + (D b).val) z)
    exact congrFun (smul_add r (A (D b)).val (D b).val).symm z

/-- The antiholomorphic block of the intrinsic Chern lift is in the
prescribed quotient graph. Complex linearity on conjugate base tangents
is used here for multiplication by i. -/
theorem FullUnitaryAtlas.horizontal_pure (x : X) (b : B) :
    ((1/2 : ℝ) • F.horizontal direct x b, (1/2 : ℝ) • F.horizontal direct x (I • b)) ∈ Γ x := by
  obtain ⟨i,hi⟩ := F.covers x
  let U := F.frame i
  let d : E →L[ℝ] (B × V) := mfderiv IX IP U.map x
  let z := (U.map x).2
  let D := F.coeff i (f x)
  let A := fun v : B => (conjugate K direct (D v)).val
  have chart (v : B) : d (F.horizontal direct x v) = (v,(A v + (D v).val) z) := by
    rw [F.horizontal_eq direct i hi v]
    exact U.deriv_inverse_right hi _
  have hI : (D (I • b)).val = (-I) • (D b).val := by
    simpa only [Complex.star_def, Complex.conj_I] using F.coeff_smul i (f x) I b
  have aI : A (I • b) = I • A b := by
    simpa only [star_neg, Complex.star_def, Complex.conj_I, neg_neg] using conjugate_of_smul direct (-I) hI
  have base : (1/2 : ℝ) • b - I • ((1/2 : ℝ) • (I • b)) = b := by
    rw [smul_comm I (1/2 : ℝ), smul_smul, I_mul_I, neg_one_smul]
    module
  have base0 : (1/2 : ℝ) • b + I • ((1/2 : ℝ) • (I • b)) = 0 := by
    rw [smul_comm I (1/2 : ℝ), smul_smul, I_mul_I, neg_one_smul]
    module
  apply (F.represents i x hi _ _).mpr
  change (d ((1/2 : ℝ) • F.horizontal direct x b),
    d ((1/2 : ℝ) • F.horizontal direct x (I • b))) ∈ productDolbeaultGraphAt D z
  rw [d.map_smul, d.map_smul, chart, chart]
  change (1/2 : ℝ) • b + I • ((1/2 : ℝ) • (I • b)) = 0 ∧
    (1/2 : ℝ) • (A b + (D b).val) z + I • ((1/2 : ℝ) • (A (I • b) + (D (I • b)).val) z) =
      (D ((1/2 : ℝ) • b - I • ((1/2 : ℝ) • (I • b)))).val z
  refine ⟨base0, ?_⟩
  rw [base,aI,hI,neg_smul]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_add, smul_neg]
  rw [smul_comm I (1/2 : ℝ) (I • A b z), smul_comm I (1/2 : ℝ) (I • (D b).val z),
    smul_smul, smul_smul, I_mul_I, neg_one_smul, neg_one_smul]
  module

/-- Two equivalent unitary atlases give the same intrinsic lift. -/
theorem FullUnitaryAtlas.horizontal_eq_of_equivalent (G : FullUnitaryAtlas (B := B) K f Γ κ)
    (changes : ∀ i j x, x ∈ (F.frame i).map.source → x ∈ (G.frame j).map.source →
      Nonempty (CompatibleManifoldChange K (F.frame i) (G.frame j) (f x))) :
    F.horizontal direct = G.horizontal direct := by
  funext x b
  obtain ⟨i,hi⟩ := F.covers x
  obtain ⟨j,hj⟩ := G.covers x
  rw [F.horizontal_eq direct i hi b, G.horizontal_eq direct j hj b]
  exact FullUnitaryFrame.localChern_eq direct hi hj (changes i j x hi hj).some
    (F.represents i) (G.represents j) b

end Atlas

end NonlinearHodge.PaperGeometry.ChernConnection

