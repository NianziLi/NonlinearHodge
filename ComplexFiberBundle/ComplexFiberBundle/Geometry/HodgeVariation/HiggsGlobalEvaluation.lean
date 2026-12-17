import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbertPairs


noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open Complex

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


def Covers (s : Finset (Disc j)) : Prop :=
  ∀ x : X, ∃ d : s, x ∈ d.val.inner

variable {s : Finset (Disc j)}

theorem exists_eval (P : Principal C j Y) (hs : Covers s) (b : Bool)
    (i : ι) (z : ℂ) : ∃! e : Space P s →L[ℂ] (Fin n → ℂ),
      ∀ v : smoothPairs P, e (embed P s v) = C.B.equivFun (pairEntry P b v i z) := by
  apply existsUnique_of_exists_of_unique
  · by_cases hz : z ∈ (j.e i).target
    · let x := (j.e i).symm z
      have hi : x ∈ (j.e i).source := (j.e i).map_target hz
      obtain ⟨d,hd⟩ := hs x
      have hm : (j.e d.val.i) x ∈ ball d.val.a ((2*d.val.r)/2) := by
        rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
        exact hd.2
      obtain ⟨p,hp⟩ := covers_ball d.val.a (2*d.val.r) (by linarith [d.val.pos]) _ hm
      refine ⟨(transfer P b i d.val.i x).comp (localEval P s d b p),?_⟩
      intro v
      rw [ContinuousLinearMap.comp_apply, localEval_embed, hp, transfer_apply,
        ← (pair_form b v).2.2 i d.val.i x hi hd.1,show (j.e i) x = z from
          (j.e i).right_inv hz]
    · exact ⟨0,fun v => by rw [(pair_form b v).1 i z hz,map_zero]; rfl⟩
  · intro e e' he he'
    apply ContinuousLinearMap.ext
    intro w
    exact congrFun ((dense_embed P s).equalizer e.continuous e'.continuous
      (funext fun v => (he v).trans (he' v).symm)) w

def value (P : Principal C j Y) (hs : Covers s) (b : Bool) (i : ι) (z : ℂ) :
    Space P s →L[ℂ] (Fin n → ℂ) := (exists_eval P hs b i z).choose

theorem value_embed (P : Principal C j Y) (hs : Covers s) (b : Bool) (i : ι) (z : ℂ)
    (v : smoothPairs P) : value P hs b i z (embed P s v) = C.B.equivFun (pairEntry P b v i z) :=
  (exists_eval P hs b i z).choose_spec.1 v

theorem embed_injective (P : Principal C j Y) (hs : Covers s) :
    Function.Injective (embed P s) := by
  intro v w h
  have he (b : Bool) (i : ι) (z : ℂ) : pairEntry P b v i z = pairEntry P b w i z := by
    apply C.B.equivFun.injective
    rw [← value_embed P hs,← value_embed P hs,h]
  apply Subtype.ext
  exact Prod.ext (funext fun i => funext fun z => he false i z)
    (funext fun i => funext fun z => he true i z)

theorem value_glue (P : Principal C j Y) (hs : Covers s) (b : Bool)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    value P hs b i (j.e i x) =
      (transfer P b i k x).comp (value P hs b k (j.e k x)) := by
  apply (exists_eval P hs b i (j.e i x)).unique (value_embed P hs b i (j.e i x))
  intro v
  rw [ContinuousLinearMap.comp_apply, value_embed,transfer_apply,
    ← (pair_form b v).2.2 i k x hi hk]

theorem value_local (P : Principal C j Y) (hs : Covers s) (d : s) (b : Bool) (p : box) :
    value P hs b d.val.i (squareMap d.val.a (2*d.val.r) p) = localEval P s d b p :=
  (exists_eval P hs b d.val.i _).unique (value_embed P hs b d.val.i _)
    (localEval_embed P s d b p)

theorem value_off (P : Principal C j Y) (hs : Covers s) (b : Bool)
    (i : ι) (z : ℂ) (hz : z ∉ (j.e i).target) : value P hs b i z = 0 := by
  apply (exists_eval P hs b i z).unique (value_embed P hs b i z)
  intro v
  rw [(pair_form b v).1 i z hz,map_zero]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
end
