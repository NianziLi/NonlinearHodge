import NonlinearBKNMorphism.Analysis.ChernLu.NativeSlices

/-!
# Differentials in the adapted atlas

These formulas are intrinsic consequences of differentiating the
projection and the local inverse identities. They apply to a general
holomorphic submersion with a smooth complex-linear splitting.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {s : M → X}

local notation "IW" => 𝓘(ℂ,W)
local notation "IE" => 𝓘(ℂ,E)
local notation "IT" => 𝓘(ℂ,E × V)
local notation "base" => chartAt E

def df (f : X → M) (t : X) : W →L[ℂ] E := mfderiv IW IE f t

def Split (f : X → M) (H : X → E →L[ℂ] W) : Prop := ∀ t v, df (E := E) (W := W) f t (H t v) = v

namespace Slices

variable (C : Slices E W V f s)

def forward (p : M) (t : X) : W →L[ℂ] E × V := mfderiv IW IT (C.e p) t

def backward (p : M) (z : E × V) : E × V →L[ℂ] W := mfderiv IT IW (C.e p).symm z

def along (p : M) (z : E × V) : V →L[ℂ] W :=
  (C.backward p z).comp (ContinuousLinearMap.inr ℂ E V)

def coeff (H : X → E →L[ℂ] W) (p : M) (z : E × V) : E →L[ℂ] V :=
  let t := (C.e p).symm z
  (ContinuousLinearMap.snd ℂ E V).comp ((C.forward p t).comp ((H t).comp (backD p z.1)))

variable (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f) {p q : M} {t : X} {z : E × V}

omit [IsManifold IE 1 M] in
theorem left (ht : t ∈ (C.e p).source) (a : W) :
    C.backward p (C.e p t) (C.forward p t a) = a := by
  have he : (C.e p).symm ∘ C.e p =ᶠ[𝓝 t] id :=
    ((C.e p).open_source.eventually_mem ht).mono fun _ h => (C.e p).left_inv h
  have hh := he.mfderiv_eq (I := IW) (I' := IW)
  rw [mfderiv_comp _ ((C.hol p).mdifferentiableAt_symm ((C.e p).map_source ht))
    ((C.hol p).mdifferentiableAt ht),mfderiv_id] at hh
  exact DFunLike.congr_fun hh a

omit [IsManifold IE 1 M] in
theorem right (hz : z ∈ (C.e p).target) (a : E × V) :
    C.forward p ((C.e p).symm z) (C.backward p z a) = a := by
  have he : C.e p ∘ (C.e p).symm =ᶠ[𝓝 z] id :=
    ((C.e p).open_target.eventually_mem hz).mono fun _ h => (C.e p).right_inv h
  have hh := he.mfderiv_eq (I := IT) (I' := IT)
  rw [mfderiv_comp _ ((C.hol p).mdifferentiableAt ((C.e p).map_target hz))
    ((C.hol p).mdifferentiableAt_symm hz),mfderiv_id] at hh
  exact DFunLike.congr_fun hh a

include hf in
theorem forward_fst (ht : t ∈ (C.e p).source) (a : W) :
    (C.forward p t a).1 = chartD p (f t) (df (E := E) (W := W) f t a) := by
  let L := ContinuousLinearMap.fst ℂ E V
  have he : L ∘ C.e p =ᶠ[𝓝 t] base p ∘ f :=
    ((C.e p).open_source.eventually_mem ht).mono fun y hy => (C.projection p y hy).2
  have hh := he.mfderiv_eq (I := IW) (I' := IE)
  rw [mfderiv_comp _ L.differentiableAt.mdifferentiableAt ((C.hol p).mdifferentiableAt ht),
    mfderiv_comp _ (chart_hol p (C.projection p _ ht).1) (hf _),mfderiv_eq_fderiv,L.fderiv] at hh
  exact DFunLike.congr_fun hh a

include hf in
theorem vertical (hz : z ∈ (C.e p).target) (v : V) :
    df (E := E) (W := W) f ((C.e p).symm z) (C.along p z v) = 0 := by
  have ht := (C.e p).map_target hz
  have he := C.forward_fst hf ht (C.along p z v)
  change (C.forward p _ (C.backward p z (0,v))).1 = _ at he
  rw [C.right hz] at he
  rw [← backD_chart p _ (C.projection p _ ht).1 (df (E := E) (W := W) f _ _), ← he]
  exact map_zero _

theorem chartD_back {x : E} (hx : x ∈ (base p).target) (v : E) :
    chartD p ((base p).symm x) (backD p x v) = v := by
  have he : base p ∘ (base p).symm =ᶠ[𝓝 x] id :=
    ((base p).open_target.eventually_mem hx).mono fun _ h => (base p).right_inv h
  have hh := he.mfderiv_eq (I := IE) (I' := IE)
  rw [mfderiv_comp _ (chart_hol p ((base p).map_target hx)) (symm_hol p hx),mfderiv_id] at hh
  exact DFunLike.congr_fun hh v

omit [IsManifold IE 1 M] in
theorem change_derivative (hp : t ∈ (C.e p).source) (hq : t ∈ (C.e q).source) (a : E × V) :
    fderiv ℂ (C.change p q) (C.e p t) a =
      (C.forward q t (C.backward p (C.e p t) a)).2 := by
  have hz := (C.e p).map_source hp
  have ht : (C.e p).symm (C.e p t) ∈ (C.e q).source := by rwa [(C.e p).left_inv hp]
  let L := ContinuousLinearMap.snd ℂ E V
  have hd := ((C.hol q).mdifferentiableAt ht).comp _ ((C.hol p).mdifferentiableAt_symm hz)
  have he := mfderiv_comp _ L.differentiableAt.mdifferentiableAt hd
  rw [mfderiv_comp _ ((C.hol q).mdifferentiableAt ht) ((C.hol p).mdifferentiableAt_symm hz),
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, L.fderiv, (C.e p).left_inv hp] at he
  exact DFunLike.congr_fun he a

include hf in
theorem change_vertical (hp : t ∈ (C.e p).source) (hq : t ∈ (C.e q).source) (v : V) :
    C.along q (C.e q t) (fderiv ℂ (C.change p q) (C.e p t) (0,v)) =
      C.along p (C.e p t) v := by
  have hv := C.vertical hf ((C.e p).map_source hp) v
  rw [(C.e p).left_inv hp] at hv
  have he := C.forward_fst hf hq (C.along p (C.e p t) v)
  rw [hv,map_zero] at he
  rw [C.change_derivative hp hq]
  change C.backward q (C.e q t) (0,(C.forward q t (C.along p (C.e p t) v)).2) = _
  rw [← he, Prod.mk.eta, C.left hq]

variable {H : X → E →L[ℂ] W}

include hf in
theorem read_lift (hH : Split f H) (hp : t ∈ (C.e p).source) (v : E) :
    C.forward p t (H t (backD p (base p (f t)) v)) =
      (v,C.coeff H p (C.e p t) v) := by
  obtain ⟨hx,he⟩ := C.projection p t hp
  apply Prod.ext
  · have hh := chartD_back ((base p).map_source hx) v
    rw [(base p).left_inv hx] at hh
    rw [C.forward_fst hf hp,hH]
    exact hh
  simp only [coeff,(C.e p).left_inv hp,he]
  rfl

include hf in
theorem change_lift (hH : Split f H)
    (hp : t ∈ (C.e p).source) (hq : t ∈ (C.e q).source) (v : E) :
    fderiv ℂ (C.change p q) (C.e p t) (v,C.coeff H p (C.e p t) v) =
      C.coeff H q (C.e q t) (fderiv ℂ (base q ∘ (base p).symm) (base p (f t)) v) := by
  have hx := (C.projection p _ hp).1
  have hy := (C.projection q _ hq).1
  have hq' : (base p).symm (base p (f t)) ∈ (base q).source := by rwa [(base p).left_inv hx]
  have hj := mfderiv_comp _ (chart_hol q hq') (symm_hol p ((base p).map_source hx))
  rw [mfderiv_eq_fderiv,(base p).left_inv hx] at hj
  have hd : fderiv ℂ (base q ∘ (base p).symm) (base p (f t)) v =
      chartD q (f t) (backD p (base p (f t)) v) := DFunLike.congr_fun hj v
  rw [C.change_derivative hp hq, ← C.read_lift hf hH hp, C.left hp, hd]
  simp only [coeff,(C.e q).left_inv hq,(C.projection q _ hq).2,
    ContinuousLinearMap.comp_apply,backD_chart q _ hy]
  rfl

end Slices
end NonlinearBKNMorphism.ChernLu.HomChart

