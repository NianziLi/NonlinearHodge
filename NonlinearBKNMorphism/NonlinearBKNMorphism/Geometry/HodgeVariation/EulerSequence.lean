import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open Function LinearMap Module
set_option maxHeartbeats 2400000

variable {A B C D E F : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

theorem finite_middle {f : A →ₗ[ℂ] B} {g : B →ₗ[ℂ] C}
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] (he : Exact f g) :
    FiniteDimensional ℂ B := by
  have h : Exact f g.rangeRestrict := by
    intro b
    rw [← he]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  exact Module.Finite.of_exact h (by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩)

theorem six_term (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C) (m : C →ₗ[ℂ] D)
    (k : D →ₗ[ℂ] E) (l : E →ₗ[ℂ] F) (hi : Injective f) (hs : Surjective l)
    (hfg : Exact f g) (hgm : Exact g m) (hmk : Exact m k) (hkl : Exact k l)
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ C]
    [FiniteDimensional ℂ D] [FiniteDimensional ℂ F] :
    finrank ℂ B + finrank ℂ D + finrank ℂ F =
      finrank ℂ E + finrank ℂ A + finrank ℂ C := by
  have := finite_middle hfg
  have := finite_middle hkl
  have h1 := g.finrank_range_add_finrank_ker
  have h2 := m.finrank_range_add_finrank_ker
  have h3 := k.finrank_range_add_finrank_ker
  have h4 := l.finrank_range_add_finrank_ker
  rw [hfg.linearMap_ker_eq,← (LinearEquiv.ofInjective f hi).finrank_eq] at h1
  rw [hgm.linearMap_ker_eq] at h2
  rw [hmk.linearMap_ker_eq] at h3
  rw [hkl.linearMap_ker_eq,range_eq_top.mpr hs,finrank_top] at h4
  omega

abbrev Coker (a : A →ₗ[ℂ] D) := D ⧸ a.range

def kmap {a : A →ₗ[ℂ] D} {b : B →ₗ[ℂ] E} {f : A →ₗ[ℂ] B} {i : D →ₗ[ℂ] E}
    (h : i.comp a = b.comp f) : ↥a.ker →ₗ[ℂ] ↥b.ker :=
  (f.comp a.ker.subtype).codRestrict b.ker fun x => by
    change b (f x.val) = 0
    rw [← b.comp_apply,← h,LinearMap.comp_apply,mem_ker.mp x.property,map_zero]

def qmap {a : A →ₗ[ℂ] D} {b : B →ₗ[ℂ] E} {f : A →ₗ[ℂ] B} {i : D →ₗ[ℂ] E}
    (h : i.comp a = b.comp f) : Coker a →ₗ[ℂ] Coker b :=
  a.range.mapQ b.range i (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,congr($h x).symm⟩)

theorem euler_add (a : A →ₗ[ℂ] D) (b : B →ₗ[ℂ] E) (c : C →ₗ[ℂ] F)
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C) (i : D →ₗ[ℂ] E) (j : E →ₗ[ℂ] F)
    (hf : Injective f) (hg : Surjective g) (hi : Injective i) (hj : Surjective j)
    (hx : Exact f g) (hy : Exact i j) (h : i.comp a = b.comp f) (u : j.comp b = c.comp g)
    [FiniteDimensional ℂ ↥a.ker] [FiniteDimensional ℂ ↥c.ker]
    [FiniteDimensional ℂ (Coker a)] [FiniteDimensional ℂ (Coker c)] :
    finrank ℂ ↥b.ker + finrank ℂ (Coker a) + finrank ℂ (Coker c) =
      finrank ℂ (Coker b) + finrank ℂ ↥a.ker + finrank ℂ ↥c.ker := by
  let d := SnakeLemma.δ' a b c f g hx i j hy h u c.ker.subtype c.exact_subtype_ker_map
    a.range.mkQ a.exact_map_mkQ_range hg hi
  refine six_term (kmap h) (kmap u) d (qmap h) (qmap u) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x y e => Subtype.ext (hf (congrArg Subtype.val e))
  · intro z
    obtain ⟨v,rfl⟩ := c.range.mkQ_surjective z
    obtain ⟨w,rfl⟩ := hj v
    exact ⟨b.range.mkQ w,rfl⟩
  · intro y
    constructor
    · intro he
      obtain ⟨x,hx'⟩ := (hx y.val).mp (congrArg Subtype.val he)
      have he' : a x = 0 := hi (by
        rw [map_zero,← i.comp_apply,h,LinearMap.comp_apply,hx']
        exact y.property)
      exact ⟨⟨x,he'⟩,Subtype.ext hx'⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (hx.apply_apply_eq_zero x.val)
  · exact SnakeLemma.exact_δ'_right a b c f g hx i j hy h u
      b.ker.subtype b.exact_subtype_ker_map c.ker.subtype c.exact_subtype_ker_map
      a.range.mkQ a.exact_map_mkQ_range hg hi (kmap u) rfl Subtype.val_injective
  · exact SnakeLemma.exact_δ'_left a b c f g hx i j hy h u
      c.ker.subtype c.exact_subtype_ker_map a.range.mkQ a.exact_map_mkQ_range
      b.range.mkQ b.exact_map_mkQ_range hg hi (qmap h) rfl a.range.mkQ_surjective
  · intro z
    obtain ⟨v,rfl⟩ := b.range.mkQ_surjective z
    constructor
    · intro hv
      obtain ⟨x,hx'⟩ := (c.exact_map_mkQ_range (j v)).mp hv
      obtain ⟨w,rfl⟩ := hg x
      obtain ⟨s,hs⟩ := (hy (v - b w)).mp (by
        rw [map_sub,← j.comp_apply,u,LinearMap.comp_apply,hx',sub_self])
      refine ⟨a.range.mkQ s,?_⟩
      change b.range.mkQ (i s) = b.range.mkQ v
      rw [hs,map_sub,b.exact_map_mkQ_range.apply_apply_eq_zero,sub_zero]
    · rintro ⟨s,hs⟩
      rw [← hs]
      obtain ⟨w,rfl⟩ := a.range.mkQ_surjective s
      change c.range.mkQ (j (i w)) = 0
      rw [hy.apply_apply_eq_zero,map_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
