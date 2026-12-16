import MeasurementChainLink
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace QuantumPublicationTargets.ChainExposure
open MatchingMatrices ChainIndices ChainAxis ChainLink
variable {d:ℕ}

theorem obj_prod (hd:2≤d) (a b c e : K→ℝ) :
    obj d a b * obj d c e = obj d (fun k=>a k*c k+b k*e k.sw) (fun k=>a k*e k+b k*c k.sw) := by
  simp only [obj,product link link_inv,Function.comp_def,kind_link hd]
theorem wp_expose (hd:2≤d) : plusP d*W d= -plusP d ∧ minusP d*W d=minusP d := by
  constructor
  · rw [obj_prod hd]
    simp only [plusP,obj,band_neg]
    congr 1 <;> funext i <;> cases hk:kind i <;> norm_num [Function.comp_def,hk,ad,ao,bd,bo,wd,wo,K.sw]
  · rw [obj_prod hd]
    congr 1 <;> funext k <;> cases k <;> norm_num [ad,ao,bd,bo,wd,wo,K.sw]

theorem delta_sp (hd:2≤d) (i:Fin d) (h:kind i=.sp) : delta i=6/5 := by
  have hs:=kind_spec hd i
  rw [h] at hs
  norm_num [delta,hs.2,ChainAxis.diag,hs.1,gamma]
theorem delta_so (hd:2≤d) (i:Fin d) (h:kind i=.so) : delta i=0 := by
  have hs:=kind_spec hd i;rw [h] at hs
  simp [delta,hs]
theorem xp_expose (hd:2≤d) : xP d*X d=xP d := by
  rw [xband,xP,obj,product link link_inv]
  congr 1 <;> funext i <;> simp only [Function.comp_apply,kind_link hd] <;> cases h:kind i <;>
    simp only [K.sw,ed,eo,wd,wo] <;> ring_nf
  · rw [delta_sp hd i h];norm_num
  · rw [delta_so hd i h];norm_num
  · rw [delta_so hd (link i) (by rw [kind_link hd,h];rfl)];norm_num
  · rw [delta_sp hd (link i) (by rw [kind_link hd,h];rfl)];norm_num

theorem w_rows (v:Fin d→ℂ) (hp:plusP d*ᵥv=0) (hm:minusP d*ᵥv=0) (he:xP d*ᵥv=0) :
    v=0 := by
  funext i
  have p:=congrFun hp i
  have m:=congrFun hm i
  have e:=congrFun he i
  simp only [plusP,minusP,xP,obj,action,Function.comp_apply,Pi.zero_apply] at p m e
  change v i=0
  cases h:kind i <;> simp [h,ad,ao,bd,bo,ed,eo,wd,wo] at p m e
  · linear_combination (1/35:ℂ)*p+(2/7:ℂ)*e
  · linear_combination (1/14:ℂ)*p+(5/7:ℂ)*e
  · linear_combination (1/2:ℂ)*p+(1/2:ℂ)*m
  · linear_combination (1/2:ℂ)*p+(1/2:ℂ)*m
  · exact p
  · exact m

#print axioms wp_expose
#print axioms xp_expose
#print axioms w_rows
end QuantumPublicationTargets.ChainExposure
