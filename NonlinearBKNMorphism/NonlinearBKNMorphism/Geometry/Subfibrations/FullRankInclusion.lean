import NonlinearBKNMorphism.Geometry.Subfibrations.ClassicalHiggs

/-! The full rank condition on the inclusion matrices gives an immersed
family and its geometric inclusion atlas. Conversely that rank condition
is forced by any realization of the same smooth map as an immersed family. -/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Adapted

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {I : TotalJ P}

namespace ImmersedFamily
local notation "D" => B × W
local notation "A" => B × V
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry

/-- An inclusion written in smooth source and ambient bundle frames,
before imposing any rank condition or submersion hypothesis. -/
structure LinearInclusion (I : TotalJ P) (W : Type u) (T : Type t)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [TopologicalSpace T] [ChartedSpace (B × W) T] where
  u : T → X
  smooth : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,B × V) ∞ u
  a : S → Chart (standardJ (B × W) T) (B × W)
  e : S → Chart I.endomorphism (A)
  c : S → B → W →L[ℂ] V
  regular : ∀ s, ContDiffAt ℝ ∞ (c s) (chartAt B s s)
  cover : ∀ s w, ∃ x, P.f (u x) = s ∧ (a s).e x = (chartAt B s s,w)
  src : ∀ s x, P.f (u x) = s → x ∈ (a s).e.source
  dst : ∀ s x, P.f (u x) = s → u x ∈ (e s).e.source
  base : ∀ s x, P.f (u x) = s →
    ∀ᶠ y in 𝓝 (u x), ((e s).e y).1 = chartAt B s (P.f y)
  inclusion : ∀ s x, P.f (u x) = s → ∀ᶠ y in 𝓝 x,
    (e s).e (u y) = (((a s).e y).1, inclusionChart (c s) ((a s).e y))

namespace LinearInclusion

variable (C : LinearInclusion I W T) {s : S} {x : T}

def du (x : T) := realD D A C.u x

def sourceD (s : S) (x : T) := realD D D (C.a s).e x
def targetD (s : S) (x : T) := realD A A (C.e s).e (C.u x)
def matrix (s : S) := C.c s (chartAt B s s)
def subspace (s : S) := (C.matrix s).toLinearMap.range

private theorem base_point (h : P.f (C.u x) = s) :
    ((C.a s).e x).1 = chartAt B s s := by
  have he := congrArg Prod.fst (C.inclusion s x h).self_of_nhds
  exact he.symm.trans ((C.base s x h).self_of_nhds.trans (congrArg (chartAt B s) h))

private theorem onto (h : P.f (C.u x) = s) : Function.Surjective (C.sourceD s x) := by
  have ha := C.src s x h
  have H := (C.a s).right ((C.a s).e.map_source ha)
  rw [(C.a s).e.left_inv ha] at H
  exact H.surjective

private theorem injective (h : P.f (C.u x) = s) : Function.Injective (C.targetD s x) :=
  ((C.e s).left (C.dst s x h)).injective

private theorem proj (h : P.f (C.u x) = s) (v : A) :
    (C.targetD s x v).1 = realD A B P.f (C.u x) v := by
  let _ := Graphs.realBaseSmooth B S
  have hd := ((C.e s).forward (C.u x) (C.dst s x h)).mdifferentiableAt one_ne_zero
  have ht : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B s) (P.f (C.u x)) := by
    rw [h]
    exact (contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := ∞) (x := s)).mdifferentiableOn
      (by simp) |>.mdifferentiableAt ((chartAt B s).open_source.mem_nhds (mem_chart_source _ _))
  have he : Prod.fst ∘ (C.e s).e =ᶠ[𝓝 (C.u x)] chartAt B s ∘ P.f := C.base s x h
  have H := realD_congr («D» := A) («A» := B) he
  rw [realD_comp (C.u x) (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst) hd,
    realD_comp (C.u x) ht (P.smooth.mdifferentiable (by simp) _),
    realD_model,hasFDerivAt_fst.fderiv] at H
  have hb : ∀ b, realD B B (chartAt B s) (P.f (C.u x)) b = b := by
    rw [h]
    exact Bochner.center_chart_derivative s
  exact (DFunLike.congr_fun H v).trans (hb _)

private theorem along (h : P.f (C.u x) = s) (v : D) :
    C.targetD s x (C.du x v) = ((C.sourceD s x v).1,
      fderiv ℝ (inclusionChart (C.c s)) ((C.a s).e x) (C.sourceD s x v)) := by
  let a := (C.a s).e
  let e := (C.e s).e
  let g := fun y : D => (y.1,inclusionChart (C.c s) y)
  have hp : DifferentiableAt ℝ (C.c s) (a x).1 := by
    rw [C.base_point h]
    exact (C.regular s).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (inclusionChart (C.c s)) (a x) := by
    let r := ContinuousLinearMap.restrictScalarsL ℂ W V ℝ ℝ
    exact (((r.differentiableAt.comp _ hp).comp _ differentiableAt_fst).clm_apply
      differentiableAt_snd)
  have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := a x)).prodMk hd.hasFDerivAt
  have hf := ((C.e s).forward _ (C.dst s x h)).mdifferentiableAt one_ne_zero
  have ha := ((C.a s).forward _ (C.src s x h)).mdifferentiableAt one_ne_zero
  have he : e ∘ C.u =ᶠ[𝓝 x] g ∘ a := C.inclusion s x h
  have H := realD_congr («D» := D) («A» := A) he
  rw [realD_comp x hf (C.smooth.mdifferentiable (by simp) _),
    realD_comp x (mdifferentiableAt_iff_differentiableAt.mpr hg.differentiableAt) ha,
    realD_model] at H
  have H' : fderiv ℝ g (a x) = _ := hg.fderiv
  rw [H'] at H
  exact DFunLike.congr_fun H v


private theorem first (h : P.f (C.u x) = s) (v : D) :
    (C.sourceD s x v).1 = realD D B (P.f ∘ C.u) x v := by
  have he := (congrArg Prod.fst (C.along h v)).symm.trans (C.proj h _)
  rw [realD_comp x (P.smooth.mdifferentiable (by simp) _) (C.smooth.mdifferentiable (by simp) _)]
  exact he

def projection (x : T) : (D) →ₗ[ℂ] B := by
  let s := P.f (C.u x)
  let L := (ContinuousLinearMap.fst ℝ B W).comp (C.sourceD s x)
  have h (v : D) : L (Complex.I • v) = Complex.I • L v :=
    congrArg Prod.fst ((C.a s).cr x (C.src s x rfl) v)
  exact {
    toFun := L
    map_add' := map_add L
    map_smul' := fun z v => by
      change L (z • v) = z • L v
      rw [complex_smul_split z v,complex_smul_split z (L v),map_add,map_smul,map_smul,h] }

theorem projection_apply (x : T) (v : D) :
    C.projection x v = (C.sourceD (P.f (C.u x)) x v).1 := rfl

private theorem vertical (x : T) (v : D) (hv : C.projection x v = 0) :
    let s := P.f (C.u x)
    C.targetD s x (C.du x v) = (0,C.matrix s (C.sourceD s x v).2) := by
  intro s
  rw [C.along (s := s) (x := x) rfl v]
  have he : (C.sourceD s x v).1 = 0 := hv
  rw [show (C.a s).e x = (chartAt B s s, ((C.a s).e x).2) from Prod.ext
    (C.base_point (s := s) (x := x) rfl) rfl,
    show C.sourceD s x v = (0,(C.sourceD s x v).2) from Prod.ext he rfl,
    inclusion_derivative ((C.regular s).differentiableAt (by simp))]
  simp [matrix]

private theorem complex_vertical (x : T) (v : D) (hv : C.projection x v = 0) :
    C.du x (Complex.I • v) = I.J (C.u x) (C.du x v) := by
  let s := P.f (C.u x)
  have hc (w : A) : C.targetD s x (I.J (C.u x) w) = Complex.I • C.targetD s x w :=
    (C.e s).cr _ (C.dst s x rfl) w
  have ha : C.sourceD s x (Complex.I • v) = Complex.I • C.sourceD s x v :=
    (C.a s).cr _ (C.src s x rfl) v
  have hI : C.projection x (Complex.I • v) = 0 := by rw [map_smul,hv,smul_zero]
  apply C.injective (s := s) (x := x) rfl
  erw [hc,C.vertical x v hv,C.vertical x _ hI,ha]
  simp [s]

/-- Full column rank of the inclusion in the chosen frames. -/
def FullRank : Prop := ∀ s, Module.finrank ℂ (C.subspace s) = Module.finrank ℂ W

variable [FiniteDimensional ℂ W]

private theorem injective_matrix (hr : C.FullRank) (s : S) : Function.Injective (C.matrix s) := by
  have h := (C.matrix s).toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℂ (C.subspace s) + _ = _ at h
  rw [hr s] at h
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

def family (hr : C.FullRank) : ImmersedFamily I (B × W) T where
  u := C.u
  smooth := C.smooth
  surj s := by
    obtain ⟨x,hx,_⟩ := C.cover s 0
    exact ⟨x,hx⟩
  π := C.projection
  projection x v := C.first (s := P.f (C.u x)) (x := x) rfl v
  onto x b := by
    obtain ⟨v,hv⟩ := C.onto (s := P.f (C.u x)) (x := x) rfl (b,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  hol := C.complex_vertical
  immersion x v hv hz := by
    let s := P.f (C.u x)
    have h : C.du x v = 0 := hz
    have ht := C.vertical x v hv
    change C.targetD s x (C.du x v) = (0,C.matrix s (C.sourceD s x v).2) at ht
    rw [h,map_zero] at ht
    have he : (C.sourceD s x v).2 = 0 := C.injective_matrix hr s
      ((congrArg Prod.snd ht).symm.trans (map_zero _).symm)
    apply ((C.a s).left (C.src s x rfl)).injective
    rw [map_zero]
    exact Prod.ext hv he

def atlas (hr : C.FullRank) : InclusionAtlas (C.family hr) :=
  ⟨C.a,C.e,C.c,C.regular,C.cover,C.src,C.dst,C.base,C.inclusion⟩

theorem fullRank_iff : C.FullRank ↔ ∃ F : ImmersedFamily I (B × W) T, F.u = C.u := by
  constructor
  · exact fun h => ⟨C.family h,rfl⟩
  · rintro ⟨F,he⟩
    let A' : InclusionAtlas F :=
      ⟨C.a,C.e,C.c,C.regular,by rw [he]; exact C.cover,by rw [he]; exact C.src,
        by rw [he]; exact C.dst,by rw [he]; exact C.base,by rw [he]; exact C.inclusion⟩
    exact A'.rank

end LinearInclusion
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
