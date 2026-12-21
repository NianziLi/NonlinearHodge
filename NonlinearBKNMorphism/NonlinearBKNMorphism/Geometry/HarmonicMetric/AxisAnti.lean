import NonlinearBKNMorphism.Geometry.Correspondence.AxesProjection
import NonlinearBKNMorphism.Geometry.Linearization.LiftBracket

/-!
# Preservation of the vertical antiholomorphic distribution

An adapted family of holomorphic axes gives the bracket test for both
connection components and for the conjugate Higgs field. The base
direction need only be fixed on each fiber. Smoothness is required
of the tested representative itself.
-/

noncomputable section
open Filter TopologicalSpace VectorField
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42

namespace NonlinearBKNMorphism.Graphs.Hamiltonian.HolomorphicAxes

open Coupling Global GeometricData

set_option maxHeartbeats 1000000

universe u v w z j
variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

section Model

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {p : M} {A A' L L' : M → M} {g : M → ℂ}

private def pairAct (P Q : M → M) (f : M → ℂ) (y : M) : ℂ :=
  (2:ℂ)⁻¹ * (fderiv ℝ f y (P y) + Complex.I * fderiv ℝ f y (Q y))

private theorem pair_grad (h : ContDiffAt ℝ ∞ g p) (hA : DifferentiableAt ℝ A p)
    (hA' : DifferentiableAt ℝ A' p) :
    DifferentiableAt ℝ (pairAct A A' g) p ∧
    ∀ u, fderiv ℝ (pairAct A A' g) p u = (2:ℂ)⁻¹ *
      (fderiv ℝ (fun y => fderiv ℝ g y (A y)) p u +
        Complex.I * fderiv ℝ (fun y => fderiv ℝ g y (A' y)) p u) := by
  have dg := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₁ := (dg.clm_apply hA).hasFDerivAt
  have h₂ := (dg.clm_apply hA').hasFDerivAt
  have d := (h₁.add (h₂.const_mul Complex.I)).const_mul ((2:ℂ)⁻¹)
  exact ⟨d.differentiableAt,fun u => DFunLike.congr_fun d.fderiv u⟩

private def rePart (A A' L L' : M → M) (p : M) : M :=
  (2:ℝ)⁻¹ • (lieBracket ℝ A L p - lieBracket ℝ A' L' p)

private def imPart (A A' L L' : M → M) (p : M) : M :=
  (2:ℝ)⁻¹ • (lieBracket ℝ A L' p + lieBracket ℝ A' L p)

private theorem pair_commutator (h : ContDiffAt ℝ ∞ g p)
    (hA : DifferentiableAt ℝ A p) (hA' : DifferentiableAt ℝ A' p)
    (hL : DifferentiableAt ℝ L p) (hL' : DifferentiableAt ℝ L' p) :
    (fderiv ℝ g p (rePart A A' L L' p) +
      Complex.I * fderiv ℝ g p (imPart A A' L L' p)) / 2 =
      pairAct A A' (pairAct L L' g) p - pairAct L L' (pairAct A A' g) p := by
  have n : minSmoothness ℝ 2 ≤ ∞ := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
  have e₁ := (pair_grad h hA hA').2
  have e₂ := (pair_grad h hL hL').2
  rw [rePart,imPart,map_smul,map_smul,map_sub,map_add,
    fderiv_apply_lieBracket h n hA hL, fderiv_apply_lieBracket h n hA' hL',
    fderiv_apply_lieBracket h n hA hL', fderiv_apply_lieBracket h n hA' hL]
  simp only [pairAct] at e₁ e₂ ⊢
  rw [e₂,e₂,e₁,e₁]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  linear_combination (norm := ring)
    ((fderiv ℝ (fun y => fderiv ℝ g y (A' y)) p (L' p) -
       fderiv ℝ (fun y => fderiv ℝ g y (L' y)) p (A' p)) / 4) * Complex.I_sq

end Model

section Product

variable {p : B × F} {A A' L L' : B × F → B × F}

private theorem first_zero (hL : DifferentiableAt ℝ L p)
    (hz : ∀ᶠ t in 𝓝 p, (L t).1 = 0) (u : B × F) : (fderiv ℝ L p u).1 = 0 := by
  have e : Prod.fst ∘ L =ᶠ[𝓝 p] fun _ => (0 : B) := hz
  have h := (hasFDerivAt_fst.comp p hL.hasFDerivAt).fderiv
  rw [e.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0:B) p).fderiv] at h
  exact (DFunLike.congr_fun h u).symm

private theorem first_slice (hL : DifferentiableAt ℝ L p) {b : B}
    (hz : ∀ᶠ z in 𝓝 p.2, (L (p.1,z)).1 = b)
    {u : B × F} (hu : u.1 = 0) : (fderiv ℝ L p u).1 = 0 := by
  have e : (Prod.fst ∘ L) ∘ (fun z => (p.1,z)) =ᶠ[𝓝 p.2] fun _ => b := hz
  have ds := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h := ((hasFDerivAt_fst.comp p hL.hasFDerivAt).comp p.2 ds).fderiv
  simp only [id_eq] at h
  rw [e.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) b p.2).fderiv] at h
  have hv : (fderiv ℝ L p (0,u.2)).1 = 0 := (DFunLike.congr_fun h u.2).symm
  rwa [show ((0:B),u.2) = u from Prod.ext hu.symm rfl] at hv

private theorem model_anti
    (hA : DifferentiableAt ℝ A p) (hA' : DifferentiableAt ℝ A' p)
    (hL : DifferentiableAt ℝ L p) (hL' : DifferentiableAt ℝ L' p)
    (az : ∀ᶠ t in 𝓝 p, (A t).1 = 0 ∧ A' t = Complex.I • A t)
    (lz : ∃ b b', ∀ᶠ z in 𝓝 p.2, (L (p.1,z)).1 = b ∧ (L' (p.1,z)).1 = b')
    (hol : DifferentiableAt ℂ
      (fun z => L (p.1,z) + Complex.I • L' (p.1,z)) p.2) :
    (rePart A A' L L' p).1 = 0 ∧
    imPart A A' L L' p = Complex.I • rePart A A' L L' p := by
  have e : A' =ᶠ[𝓝 p] (fun t => Complex.I • A t) := az.mono fun _ ht => ht.2
  constructor
  · have az' : ∀ᶠ t in 𝓝 p, (A' t).1 = 0 := by
      filter_upwards [az] with t ht
      rw [ht.2, Prod.smul_fst, ht.1,smul_zero]
    obtain ⟨b,b',hz⟩ := lz
    have r := first_slice hL (hz.mono fun _ ht => ht.1) az.self_of_nhds.1
    have s := first_slice hL' (hz.mono fun _ ht => ht.2) az'.self_of_nhds
    simp only [rePart,lieBracket_eq, Prod.smul_fst,Prod.fst_sub,first_zero hA
      (az.mono fun _ ht => ht.1),first_zero hA' az',r,s,sub_zero,smul_zero]
  have da (u : B × F) : fderiv ℝ A' p u = Complex.I • fderiv ℝ A p u := by
    rw [e.fderiv_eq, fderiv_fun_const_smul hA]
    rfl
  let f := fun z => L (p.1,z) + Complex.I • L' (p.1,z)
  have ds := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have d : ∀ b, fderiv ℂ f p.2 b = fderiv ℝ L p (0,b) +
      Complex.I • fderiv ℝ L' p (0,b) := by
    intro b
    have df := ((hL.hasFDerivAt.add (hL'.hasFDerivAt.const_smul Complex.I)).comp p.2 ds)
    change HasFDerivAt f _ p.2 at df
    have eq := df.fderiv
    change DifferentiableAt ℂ f p.2 at hol
    rw [hol.fderiv_restrictScalars ℝ] at eq
    exact DFunLike.congr_fun eq b
  have h : fderiv ℂ f p.2 (Complex.I • (A p).2) =
      Complex.I • fderiv ℂ f p.2 (A p).2 := map_smul _ _ _
  have hx : ((0:B),(A p).2) = A p := Prod.ext az.self_of_nhds.1.symm rfl
  have hy : ((0:B),Complex.I • (A p).2) = A' p := by
    rw [e.eq_of_nhds, ← hx,Prod.smul_mk,smul_zero]
  rw [d,d,hx,hy,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul] at h
  simp only [imPart,rePart,lieBracket_eq,da]
  rw [smul_comm Complex.I ((2:ℝ)⁻¹)]
  congr 1
  rw [smul_sub,smul_sub,smul_sub,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul]
  rw [show fderiv ℝ L p (A' p) = _ from eq_sub_of_add_eq h]
  abel

end Product

open LocalField

variable {V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
  {U : Opens (B × F)} {ι : Type j} {t : B × F}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IM" => 𝓘(ℝ,B × F)

section Chart

variable (c : ChartFamily (B × V) X U ι) (i : ι)
  {A L : (x : X) → ComplexTangent B V x}

private def coord (a : (x : X) → RealT B V x) (t : B × F) : B × F :=
  D (B × V) (B × F) (c.p i).symm (c.p i t) (a (c.p i t))

private theorem coord_diff (ht : t ∈ U) {a : (x : X) → RealT B V x}
    (ha : SmoothTangentAt B V a (c.p i t)) : DifferentiableAt ℝ (coord c i a) t := by
  have d := (tangent_eval (c.inverse ht i) ha).comp t (c.forward ht i)
  exact (contMDiffAt_iff_contDiffAt.mp d).differentiableAt (by simp)

omit [IsManifold IX ∞ X] in
private theorem action_in_chart (ht : t ∈ U) (a : ComplexTangent B V (c.p i t))
    {g : X → ℂ} {f : B × F → ℂ} (he : g ∘ c.p i =ᶠ[𝓝 t] f)
    (hf : DifferentiableAt ℝ f t) :
    tangentAction B V (c.p i t) a g =
      (fderiv ℝ f t (D (B × V) (B × F) (c.p i).symm (c.p i t) (vr a)) +
        Complex.I * fderiv ℝ f t (D (B × V) (B × F) (c.p i).symm (c.p i t) (vi a))) / 2 := by
  let p := c.p i
  have eq : p.symm (p t) = t := p.left_inv (c.mem i ht)
  have h : Tendsto p.symm (𝓝 (p t)) (𝓝 t) := by
    simpa only [eq] using (p.continuousAt_symm (p.map_source (c.mem i ht))).tendsto
  have eg : g =ᶠ[𝓝 (p t)] f ∘ p.symm := by
    filter_upwards [p.open_target.eventually_mem (p.map_source (c.mem i ht)),h.eventually he]
      with y hy ey
    exact (congrArg g (p.right_inv hy).symm).trans ey
  have d := eg.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,ℂ))
  have df : DifferentiableAt ℝ f (p.symm (p t)) := by rw [eq]; exact hf
  rw [mfderiv_comp _ df.mdifferentiableAt ((c.inverse ht i).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,eq] at d
  unfold tangentAction scalarD
  rw [d]
  rfl

local notation "R" a:max => coord c i (fun x => vr (a x))
local notation "I₀" a:max => coord c i (fun x => vi (a x))

omit [IsManifold IX ∞ X] in
private theorem scalar_action (ht : t ∈ U) (A : (x : X) → ComplexTangent B V x)
    {f : B × F → ℂ} {g : X → ℂ} (he : g ∘ c.p i =ᶠ[𝓝 t] f)
    (hf : DifferentiableAt ℝ f t) :
    fieldAction B V A g (c.p i t) = pairAct (R A) (I₀ A) f t := by
  rw [fieldAction, action_in_chart c i ht _ he hf, pairAct, div_eq_inv_mul]
  rfl

private theorem nested_action (ht : t ∈ U) (A : (x : X) → ComplexTangent B V x)
    (hL : SmoothComplexAt B V L (c.p i t)) {g : X → ℂ}
    (hg : ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g (c.p i t)) :
    fieldAction B V A (fieldAction B V L g) (c.p i t) =
      pairAct (R A) (I₀ A) (pairAct (R L) (I₀ L) (g ∘ c.p i)) t := by
  have h := contMDiffAt_iff_contDiffAt.mp (hg.comp t (c.forward ht i))
  refine scalar_action c i ht A ?_ (pair_grad h
    (coord_diff c i ht hL.1) (coord_diff c i ht hL.2)).1
  filter_upwards [U.isOpen.eventually_mem ht,(h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz dz
  exact scalar_action c i hz L EventuallyEq.rfl (dz.differentiableAt (by simp))

private theorem scalar_bracket (ht : t ∈ U)
    (hA : SmoothComplexAt B V A (c.p i t)) (hL : SmoothComplexAt B V L (c.p i t))
    (b : ComplexTangent B V (c.p i t))
    (hb : D (B × V) (B × F) (c.p i).symm (c.p i t) (vr b) =
       rePart (R A) (I₀ A) (R L) (I₀ L) t)
    (hb' : D (B × V) (B × F) (c.p i).symm (c.p i t) (vi b) =
       imPart (R A) (I₀ A) (R L) (I₀ L) t)
    (g : X → ℂ) (hg : ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g (c.p i t)) :
    tangentAction B V (c.p i t) b g =
      fieldAction B V A (fieldAction B V L g) (c.p i t) -
      fieldAction B V L (fieldAction B V A g) (c.p i t) := by
  have h := contMDiffAt_iff_contDiffAt.mp (hg.comp t (c.forward ht i))
  rw [nested_action c i ht A hL hg, nested_action c i ht L hA hg,
    action_in_chart c i ht b EventuallyEq.rfl (h.differentiableAt (by simp)), hb, hb']
  exact pair_commutator h (coord_diff c i ht hA.1) (coord_diff c i ht hA.2)
    (coord_diff c i ht hL.1) (coord_diff c i ht hL.2)

end Chart

variable [FiniteDimensional ℂ B] [FiniteDimensional ℝ V]
  [T2Space X] [SecondCountableTopology X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {x : X} {m : FiberComoment B V P.f}

section Coordinates

variable (c : AdaptedCoordinates (P := P) H x U ι) (i : ι)

local notation "p₀" => c.charts.p i
local notation "D₀" => D (B × V) (B × F) (OpenPartialHomeomorph.symm p₀) (p₀ t)

private theorem rotate (ht : t ∈ U) (a : verticalSpace B V P.f (p₀ t)) :
    (D₀ a.val).1 = 0 ∧ D₀ (P.J _ a).val = Complex.I • D₀ a.val := by
  have inj : Function.Injective (axisCoord (B := B) (P.f x)) :=
    Function.LeftInverse.injective (g := fun b => baseAxis (P.f x) b (P.f x))
      (center_axis (P.f x))
  have h := push_projection (P := P) H (P.f x) c.charts c.region c.adapt i t ht a.val
  have h₀ : D (B × V) B P.f (p₀ t) a.val = 0 := a.property
  rw [h₀,map_zero] at h
  have hv : (D₀ a.val).1 = 0 :=
    inj (h.symm.trans (map_zero (D B B (chartAt B (P.f x)) (P.f x))).symm)
  have e : ((0:B),(D₀ a.val).2) = D₀ a.val := Prod.ext hv.symm rfl
  have r := c.hol i t ht (D₀ a.val).2
  erw [e,c.charts.dp_dq ht i,(inducedJ P H).vertical] at r
  refine ⟨hv,?_⟩
  erw [← r,c.charts.dq_dp ht i]
  exact Prod.ext (by simp [hv]) rfl

private theorem anti_coords (ht : t ∈ U) (a : ComplexTangent B V (p₀ t))
    (ha : a ∈ P.T01 (p₀ t)) :
    (D₀ (vr a)).1 = 0 ∧ D₀ (vi a) = Complex.I • D₀ (vr a) := by
  obtain ⟨v,rfl⟩ := (verticalGraphs P _ _).2.mp ha
  exact rotate c i ht v

private theorem class_coords (ht : t ∈ U) (a : ComplexTangent B V (p₀ t))
    (u : P.T10 (p₀ t)) (ha : (P.T01 (p₀ t)).mkQ a = (P.T01 (p₀ t)).mkQ u.val) :
    ((D₀ (vr a)).1 = 0 ∧ (D₀ (vi a)).1 = 0) ∧
    D₀ (vr a) + Complex.I • D₀ (vi a) =
      D₀ (realVertical P _ u).val + D₀ (realVertical P _ u).val := by
  obtain ⟨h₁,h₂⟩ := anti_coords c i ht _ ((quotient_eq_iff _ _ _).mp ha)
  have h₃ : (D₀ (vr u.val)).1 = 0 ∧ D₀ (vi u.val) = -(Complex.I • D₀ (vr u.val)) := by
    obtain ⟨v,hv⟩ := (verticalGraphs P _ _).1.mp u.property
    rw [hv]
    change (D₀ v.val).1 = 0 ∧ D₀ (-(P.J _ v).val) = -(Complex.I • D₀ v.val)
    erw [map_neg, (rotate c i ht v).2]
    exact ⟨(rotate c i ht v).1,rfl⟩
  erw [vr_sub,map_sub,Prod.fst_sub,h₃.1,sub_zero] at h₁
  erw [vi_sub,vr_sub,map_sub,map_sub,h₃.2,smul_sub] at h₂
  have e := sub_eq_iff_eq_add.mp h₂
  refine ⟨⟨h₁,?_⟩,?_⟩
  · rw [e]
    simp only [Prod.fst_add,Prod.fst_sub,Prod.fst_neg,Prod.smul_fst,h₁,h₃.1,smul_zero,
      sub_zero,neg_zero,add_zero]
  · change _ = D₀ (vr u.val) + D₀ (vr u.val)
    rw [e,smul_add,smul_sub,smul_neg]
    simp only [smul_smul,Complex.I_mul_I,neg_one_smul]
    abel

end Coordinates

section Axes

variable (d : HolomorphicAxes H θ θbar m x U ι) (i : ι)

local notation "p₀" => d.coordinates.charts.p i
local notation "D₀" => D (B × V) (B × F) (OpenPartialHomeomorph.symm p₀) (p₀ t)
local notation "G" => d.coordinates.charts.push (generators θ θbar (P.f x))

private theorem same_fiber (ht : t ∈ U) (hp : p₀ t = x) {z : F} (hz : (t.1,z) ∈ U) :
    P.f (p₀ (t.1,z)) = P.f x := by
  have e := d.coordinates.adapt i t ht
  rw [hp] at e
  exact (chartAt B (P.f x)).injOn
    (d.coordinates.region _ (d.coordinates.charts.covers i hz)) (mem_chart_source _ _)
    ((d.coordinates.adapt i _ hz).trans e.symm)

private theorem intrinsic_coord (ht : t ∈ U) (hf : P.f (p₀ t) = P.f x) (b : B) :
    D₀ (realVertical P _ (intrinsic θ θbar (p₀ t) b)).val =
      (0,(G b i t).2) := by
  have e : G b i t = D₀ (realVertical P _ (intrinsic θ θbar (p₀ t) b)).val := by
    change D₀ (realVertical P _ (intrinsic θ θbar (p₀ t)
      (baseAxis (P.f x) (axisCoord (P.f x) b) (P.f (p₀ t))))).val = _
    rw [hf,center_axis]
  rw [e]
  exact Prod.ext (rotate d.coordinates i ht _).1 rfl

private theorem conjugate_coord (ht : t ∈ U) (hf : P.f (p₀ t) = P.f x) (b : B) :
    D₀ (realVertical P _ (θbar (p₀ t) (baseBar b))).val =
      -((0:B),(G b i t).2) - Complex.I • ((0:B),(G (Complex.I • b) i t).2) := by
  have e : realVertical P _ (θbar (p₀ t) (baseBar b)) =
      -realVertical P _ (intrinsic θ θbar (p₀ t) b) -
       P.J _ (realVertical P _ (intrinsic θ θbar (p₀ t) (Complex.I • b))) := by
    rw [(intrinsic_parts (θ := θ) (p₀ t) b).2, ← realVertical_I]
    rfl
  erw [e,Submodule.coe_sub,Submodule.coe_neg,map_sub,map_neg,
    (rotate d.coordinates i ht _).2,intrinsic_coord d i ht hf,intrinsic_coord d i ht hf]

private theorem conjugate_regular (ht : t ∈ U) (hp : p₀ t = x)
    (a : S → B) (L : (y : X) → ComplexTangent B V y)
    (he : ∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y) =
      (P.T01 y).mkQ (θbar y (baseBar (a (P.f y)))).val) :
    let R := coord d.coordinates.charts i (fun q => vr (L q))
    let J := coord d.coordinates.charts i (fun q => vi (L q))
    (∀ᶠ p in 𝓝 t, (R p).1 = 0 ∧ (J p).1 = 0) ∧
      DifferentiableAt ℂ (fun z => R (t.1,z) + Complex.I • J (t.1,z)) t.2 := by
  have hn : Tendsto p₀ (𝓝 t) (𝓝 x) := by
    simpa only [hp] using (d.coordinates.charts.forward ht i).continuousAt.tendsto
  let b := a (P.f x)
  let S₀ := fun u z => ((0:B),(G u i (t.1,z)).2)
  have hs (u : B) : DifferentiableAt ℂ (S₀ u) t.2 :=
    (differentiableAt_const _).prodMk (d.vertical u i _ ht)
  have dg := (hs b).neg.sub ((hs (Complex.I • b)).const_smul Complex.I)
  constructor
  · filter_upwards [U.isOpen.eventually_mem ht,hn.eventually he] with y hy ey
    exact (class_coords d.coordinates i hy _ _ ey).1
  · apply (dg.add dg).congr_of_eventuallyEq
    have h : Tendsto (fun z => (t.1,z)) (𝓝 t.2) (𝓝 t) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [h.eventually (U.isOpen.eventually_mem ht), h.eventually (hn.eventually he)]
      with z hz ez
    have ef := same_fiber d i ht hp hz
    have ec := (class_coords d.coordinates i hz _ _ ez).2
    rw [ef,conjugate_coord d i hz ef] at ec
    exact ec

end Axes

section Distribution

variable (c : AdaptedCoordinates (P := P) H x U ι)
  {A L : (x : X) → ComplexTangent B V x}

private theorem anti_vector {r s : B × F} (hr : r.1 = 0) (hs : s = Complex.I • r) :
    ∃ b : P.T01 x, c.coordinates (vr b.val) = r ∧ c.coordinates (vi b.val) = s := by
  let k := c.coordinates.symm r
  have hk : D (B × V) B P.f x k = 0 := by
    rw [← c.projection]
    exact (congrArg Prod.fst (c.coordinates.apply_symm_apply r)).trans hr
  let a : verticalSpace B V P.f x := ⟨k,hk⟩
  have e : c.coordinates a.val = r := c.coordinates.apply_symm_apply r
  refine ⟨⟨vec a.val (P.J x a).val, a, rfl⟩,e,?_⟩
  change c.coordinates (P.J x a).val = s
  rw [hs,← e,c.read,c.read,c.rotation,Prod.smul_mk,smul_zero]

local notation "R" a:max => coord c.charts c.index (fun x => vr (a x))
local notation "I₀" a:max => coord c.charts c.index (fun x => vi (a x))

private theorem bracket_at (hA : SmoothComplexAt B V A x) (hL : SmoothComplexAt B V L x)
    (ha : ∀ y, A y ∈ P.T01 y)
    (hz : ∃ b b', ∀ᶠ z in 𝓝 c.point.2, ((R L) (c.point.1,z)).1 = b ∧
      ((I₀ L) (c.point.1,z)).1 = b')
    (hh : DifferentiableAt ℂ
      (fun z => (R L) (c.point.1,z) + Complex.I • (I₀ L) (c.point.1,z)) c.point.2) :
    BracketIn B V A L x (P.T01 x) := by
  have eA : SmoothComplexAt B V A (c.charts.p c.index c.point) := by
    rw [c.at_center]; exact hA
  have eL : SmoothComplexAt B V L (c.charts.p c.index c.point) := by
    rw [c.at_center]; exact hL
  have a : ∀ᶠ p in 𝓝 c.point, ((R A) p).1 = 0 ∧ (I₀ A) p = Complex.I • (R A) p := by
    filter_upwards [U.isOpen.eventually_mem c.mem] with p hp
    exact anti_coords c c.index hp _ (ha _)
  have m := model_anti (coord_diff c.charts c.index c.mem eA.1)
    (coord_diff c.charts c.index c.mem eA.2)
    (coord_diff c.charts c.index c.mem eL.1)
    (coord_diff c.charts c.index c.mem eL.2) a hz hh
  obtain ⟨b,hr,hi⟩ := anti_vector c m.1 m.2
  have h := scalar_bracket c.charts c.index c.mem eA eL
  rw [c.at_center] at h
  exact ⟨b,h b.val hr hi⟩

end Distribution

/-- Holomorphic real generators in an adapted family imply the intrinsic
bracket test for the conjugate Higgs field. -/
theorem preservesAnti {W : X → Opens (B × F)} {J : X → Type j}
    (q : (x : X) → HolomorphicAxes H θ θbar m x (W x) (J x)) :
    PreservesAnti P (fun y b => (P.T01 y).mkQ (θbar y (baseBar b)).val) := by
  intro x a L hL he Z hZ
  let c := (q x).coordinates
  have h := conjugate_regular (q x) c.index c.mem c.at_center a L he
  have hj : Tendsto (fun z => (c.point.1,z)) (𝓝 c.point.2) (𝓝 c.point) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact bracket_at c hZ hL (fun y => (Z y).property) ⟨0,0,hj.eventually h.1⟩ h.2

section Horizontal

variable (d : HolomorphicAxes H θ θbar m x U ι) (i : ι)

local notation "p₀" => d.coordinates.charts.p i
local notation "D₀" => D (B × V) (B × F) (OpenPartialHomeomorph.symm p₀) (p₀ t)
local notation "K" => d.coordinates.charts.push (lifts (P := P) H (P.f x))

private theorem lift_coord (ht : t ∈ U) (hf : P.f (p₀ t) = P.f x) (b : B) :
    D₀ (H.lift (p₀ t) b) = (b,(K b i t).2) := by
  have e : K b i t = D₀ (H.lift (p₀ t) b) := by
    change D₀ (H.lift (p₀ t) (baseAxis (P.f x) (axisCoord (P.f x) b) (P.f (p₀ t)))) = _
    rw [hf,center_axis]
  rw [← e]
  exact Prod.ext ((projects (H := H) (θ := θ) (θbar := θbar) (P.f x) d.coordinates.charts
    d.coordinates.region d.coordinates.adapt).1 b i t ht) rfl

private theorem lift_class (ht : t ∈ U) (hf : P.f (p₀ t) = P.f x)
    (a : ComplexTangent B V (p₀ t)) (u v : B)
    (ha : (P.T01 (p₀ t)).mkQ a = (P.T01 (p₀ t)).mkQ
      (vec (H.lift (p₀ t) u) (H.lift (p₀ t) v))) :
    ((D₀ (vr a)).1 = u ∧ (D₀ (vi a)).1 = v) ∧
    D₀ (vr a) + Complex.I • D₀ (vi a) =
      (u,(K u i t).2) + Complex.I • (v,(K v i t).2) := by
  obtain ⟨h₁,h₂⟩ := anti_coords d.coordinates i ht _ ((quotient_eq_iff _ _ _).mp ha)
  erw [vr_sub,map_sub,Prod.fst_sub,lift_coord d i ht hf] at h₁
  erw [vi_sub,vr_sub,map_sub,map_sub,lift_coord d i ht hf,lift_coord d i ht hf] at h₂
  have h₃ : (D₀ (vr a)).1 = u := sub_eq_zero.mp h₁
  have e := sub_eq_iff_eq_add.mp h₂
  refine ⟨⟨h₃,?_⟩,?_⟩
  · rw [e,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,h₃,sub_self,smul_zero,zero_add]
  · rw [e,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
    abel

private theorem lift_regular (ht : t ∈ U) (hp : p₀ t = x)
    (a b : S → B) (L : (y : X) → ComplexTangent B V y)
    (he : ∀ᶠ y in 𝓝 x, (P.T01 y).mkQ (L y) = (P.T01 y).mkQ
      (vec (H.lift y (a (P.f y))) (H.lift y (b (P.f y))))) :
    let R := coord d.coordinates.charts i (fun q => vr (L q))
    let J := coord d.coordinates.charts i (fun q => vi (L q))
    (∃ u v, ∀ᶠ z in 𝓝 t.2, (R (t.1,z)).1 = u ∧ (J (t.1,z)).1 = v) ∧
      DifferentiableAt ℂ (fun z => R (t.1,z) + Complex.I • J (t.1,z)) t.2 := by
  have hn : Tendsto p₀ (𝓝 t) (𝓝 x) := by
    simpa only [hp] using (d.coordinates.charts.forward ht i).continuousAt.tendsto
  have h : Tendsto (fun z => (t.1,z)) (𝓝 t.2) (𝓝 t) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  let S₀ := fun u z => (u,(K u i (t.1,z)).2)
  have hs (u : B) : DifferentiableAt ℂ (S₀ u) t.2 :=
    (differentiableAt_const _).prodMk (d.horizontal u i _ ht)
  refine ⟨⟨a (P.f x), b (P.f x),?_⟩,?_⟩
  · filter_upwards [h.eventually (U.isOpen.eventually_mem ht),h.eventually (hn.eventually he)]
      with z hz ez
    have ef := same_fiber d i ht hp hz
    have ec := (lift_class d i hz ef _ _ _ ez).1
    rw [ef] at ec
    exact ec
  · apply ((hs (a (P.f x))).add ((hs (b (P.f x))).const_smul Complex.I)).congr_of_eventuallyEq
    filter_upwards [h.eventually (U.isOpen.eventually_mem ht), h.eventually (hn.eventually he)]
      with z hz ez
    have ef := same_fiber d i ht hp hz
    have ec := (lift_class d i hz ef _ _ _ ez).2
    rw [ef] at ec
    exact ec

end Horizontal

variable {W : X → Opens (B × F)} {J : X → Type j}
    (q : (x : X) → HolomorphicAxes H θ θbar m x (W x) (J x))

include q

private theorem projected {Q : (y : X) → B → RelativeQuotient P y}
    (r : B → B) (he : ∀ y b, (P.T01 y).mkQ (vec (H.lift y b) (H.lift y (r b))) = Q y b) :
    PreservesAnti P Q := by
  intro x a L hL hq Z hZ
  let c := (q x).coordinates
  have h := lift_regular (q x) c.index c.mem c.at_center a (r ∘ a) L
    (hq.mono fun y hy => hy.trans (he _ _).symm)
  exact bracket_at c hZ hL (fun y => (Z y).property) h.1 h.2

/-- The holomorphic part of the geometric connection preserves the
vertical antiholomorphic distribution. -/
theorem relativeLift {A : AlmostConnection P} (ha : InducesPartial P H A) :
    RelativeLift A :=
  projected q (fun b => -(Complex.I • b)) ha

/-- The antiholomorphic part has the same bracket property. -/
theorem lifting {D : QuotientDbar P} (hd : InducesDbar P H D) :
    Lifting D :=
  projected q (fun b => Complex.I • b) (fun y b => hd y (baseBar b))

end NonlinearBKNMorphism.Graphs.Hamiltonian.HolomorphicAxes
