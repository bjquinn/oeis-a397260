import Scale9x0
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe9_8897 : Region roster9 9 8897 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_8898 : Region roster9 9 8898 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_889999 : Region roster9 9 889999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_88999 : Region roster9 9 88999 4 := by
  apply twig (by decide) (by decide) (by decide) [889999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_889999

theorem stripe9_8899 : Region roster9 9 8899 3 := by
  apply twig (by decide) (by decide) (by decide) [88999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_88999

theorem stripe9_889 : Region roster9 9 889 2 := by
  apply twig (by decide) (by decide) (by decide) [8897,8898,8899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe9_8897
  · exact stripe9_8898
  · exact stripe9_8899

theorem stripe9_88 : Region roster9 9 88 1 := by
  apply twig (by decide) (by decide) (by decide) [886,887,888,889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe9_886
  · exact stripe9_887
  · exact stripe9_888
  · exact stripe9_889

theorem stripe9_893 : Region roster9 9 893 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe9_894 : Region roster9 9 894 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe9_8959 : Region roster9 9 8959 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_895 : Region roster9 9 895 2 := by
  apply twig (by decide) (by decide) (by decide) [8959] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_8959

theorem stripe9_896999 : Region roster9 9 896999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89699 : Region roster9 9 89699 4 := by
  apply twig (by decide) (by decide) (by decide) [896999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_896999

theorem stripe9_8969 : Region roster9 9 8969 3 := by
  apply twig (by decide) (by decide) (by decide) [89699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_89699

theorem stripe9_896 : Region roster9 9 896 2 := by
  apply twig (by decide) (by decide) (by decide) [8969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_8969

theorem stripe9_8978 : Region roster9 9 8978 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_897999 : Region roster9 9 897999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89799 : Region roster9 9 89799 4 := by
  apply twig (by decide) (by decide) (by decide) [897999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_897999

theorem stripe9_8979 : Region roster9 9 8979 3 := by
  apply twig (by decide) (by decide) (by decide) [89799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_89799

theorem stripe9_897 : Region roster9 9 897 2 := by
  apply twig (by decide) (by decide) (by decide) [8978,8979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe9_8978
  · exact stripe9_8979

theorem stripe9_898799 : Region roster9 9 898799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89879 : Region roster9 9 89879 4 := by
  apply twig (by decide) (by decide) (by decide) [898799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_898799

theorem stripe9_8987 : Region roster9 9 8987 3 := by
  apply twig (by decide) (by decide) (by decide) [89879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_89879

theorem stripe9_8988 : Region roster9 9 8988 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_898999 : Region roster9 9 898999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89899 : Region roster9 9 89899 4 := by
  apply twig (by decide) (by decide) (by decide) [898999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_898999

theorem stripe9_8989 : Region roster9 9 8989 3 := by
  apply twig (by decide) (by decide) (by decide) [89899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_89899

theorem stripe9_898 : Region roster9 9 898 2 := by
  apply twig (by decide) (by decide) (by decide) [8987,8988,8989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe9_8987
  · exact stripe9_8988
  · exact stripe9_8989

theorem stripe9_8995 : Region roster9 9 8995 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_899699 : Region roster9 9 899699 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe9_89969 : Region roster9 9 89969 4 := by
  apply twig (by decide) (by decide) (by decide) [899699] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe9_899699

#print axioms stripe9_89969
end RecordPacking.Thin
